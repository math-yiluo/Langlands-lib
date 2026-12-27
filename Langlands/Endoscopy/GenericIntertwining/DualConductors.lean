import Langlands.Endoscopy.GenericIntertwining.ReflectedConductors
import Langlands.LocalFactor.Ramification.FiniteFormalPropertiesProof
import Langlands.Weil.Representation.DualClasses

/-! # Inertia conductors and reflected tests for dual pairs -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization

open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne ConductorExponent
open Langlands.Endoscopy.LocalFactor CoTempered.ReflectionAdjoint Weil.Local
open Ramification.Padic Ramification.HerbrandBridge
open SpectralConductor (dataM inertiaM)

universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

section Inertia

variable {A : FiniteRepresentation.{0,u,max u v} ℂ (weilSubgroup F (base F))}
    (P : Presentation.{u,v} F A)

/-- Use the same finite Galois extension for the contragredient. -/
abbrev dualPresentation (P : Presentation.{u,v} F A) : Presentation.{u,v} F A.dual :=
  ⟨P.extension, by
    intro w hw
    have hx : A.representation (baseInclusion F w.val⁻¹) = 1 :=
      P.kernel_le ((weilInertiaRestriction F P.extension).toMonoidHom.ker.inv_mem hw)
    change A.representation.dual (baseInclusion F w.val) = 1
    rw [Representation.dual_apply, ← map_inv, hx]
    rfl⟩

variable (hs : Function.Surjective (weilInertiaRestriction F P.extension))

theorem dualPresentation_action (P : Presentation.{u,v} F A)
    (hs : Function.Surjective (weilInertiaRestriction F P.extension)) :
    (dualPresentation P).representation hs = (P.representation hs).dual := by
  apply MonoidHom.ext
  intro g
  obtain ⟨w, rfl⟩ := hs g
  have he := FiniteInertiaPresentation.representation_apply P hs w⁻¹
  rw [map_inv] at he
  exact (FiniteInertiaPresentation.representation_apply (dualPresentation P) hs w).trans
    (congrArg (Module.Dual.transpose (R := ℂ)) he.symm)

/-- Duality leaves the ordinary Artin conductor of the presentation unchanged. -/
theorem dualPresentation_artin (P : Presentation.{u,v} F A)
    (hs : Function.Surjective (weilInertiaRestriction F P.extension)) :
    (dualPresentation P).artinConductor hs = P.artinConductor hs := by
  let : IsScalarTower (Padic p) F.Carrier (absoluteFiniteExtension F P.extension).Carrier :=
    IsScalarTower.of_algebraMap_eq' rfl
  let T := dataM F P.extension
  change inertiaArtinConductor T F.Carrier ((dualPresentation P).representation hs) =
    inertiaArtinConductor T F.Carrier (P.representation hs)
  rw [dualPresentation_action]
  let := inertiaIntegerAction T F.Carrier
  have := SpectralConductor.inertiaIntegerAction_faithful' T F.Carrier
  have := SpectralConductor.integerRing_noetherian' T
  have : Finite (inertiaM F P.extension) := SpectralConductor.inertiaM_finite F P.extension
  exact Ramification.artinConductor_dual T.Integers (inertiaM F P.extension) (P.representation hs)

set_option maxHeartbeats 600000 in
private theorem finite_fixed_rank (P : Presentation.{u,v} F A)
    (hs : Function.Surjective (weilInertiaRestriction F P.extension)) :
    (FiniteRepresentation.invariants (CommonClosureWeilDeligne.inertia F (base F)) A).rank =
      Module.finrank ℂ (fixedVectors (P.representation hs) ⊤) := by
  have he : A.invariantSubspace (CommonClosureWeilDeligne.inertia F (base F)) =
      fixedVectors (P.representation hs) ⊤ := by
    apply Submodule.ext
    intro x
    change (∀ w : CommonClosureWeilDeligne.inertia F (base F), A.representation w.val x = x) ↔
      ∀ g : (⊤ : Subgroup (inertiaM F P.extension)), P.representation hs g.val x = x
    constructor
    · intro hx g
      obtain ⟨w, hw⟩ := hs g.val
      rw [← hw, FiniteInertiaPresentation.representation_apply]
      exact hx ⟨baseInclusion F w.val, w.property⟩
    · intro hx w
      let i : localInertia F := ⟨w.val.val, w.property⟩
      have h := hx ⟨weilInertiaRestriction F P.extension i, Subgroup.mem_top _⟩
      change (P.representation hs) (weilInertiaRestriction F P.extension i) x = x at h
      rw [FiniteInertiaPresentation.representation_apply] at h
      exact h
  rw [← he]
  rfl

private theorem fixed_rank_dual {H : Type*} [Group H] [Finite H] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ H V) :
    Module.finrank ℂ (fixedVectors ρ.dual ⊤) = Module.finrank ℂ (fixedVectors ρ ⊤) := by
  have h := Ramification.fixedCodimension_dual H ρ ⊤
  have h₁ := Submodule.finrank_le (fixedVectors ρ.dual ⊤)
  have h₂ := Submodule.finrank_le (fixedVectors ρ ⊤)
  unfold Ramification.fixedCodimension at h
  rw [Subspace.dual_finrank_eq] at h h₁
  omega

theorem dualPresentation_inertia (P : Presentation.{u,v} F A)
    (hs : Function.Surjective (weilInertiaRestriction F P.extension)) :
    (FiniteRepresentation.invariants (CommonClosureWeilDeligne.inertia F (base F)) A.dual).rank =
      (FiniteRepresentation.invariants (CommonClosureWeilDeligne.inertia F (base F)) A).rank := by
  rw [finite_fixed_rank (dualPresentation P) hs, finite_fixed_rank P hs, dualPresentation_action]
  exact fixed_rank_dual (H := inertiaM F P.extension) (P.representation hs)

end Inertia

variable {A B : Pair.{u,v} F (base F)} {C : Conventions.{u,v} F (base F)}

/-- Equality of the dimensions of the two inertia-fixed monodromy kernels
suffices for equality of the full exponents of contragredients. -/
theorem fullExponent_dual (C : Conventions.{u,v} F (base F))
    (P : Presentation.{u,v} F A.toFiniteRepresentation)
    (hs : Function.Surjective (weilInertiaRestriction F P.extension))
    (hk : (A.inertiaKernelRepresentation (CommonClosureWeilDeligne.inertia F (base F))).rank =
      (A.dual.inertiaKernelRepresentation (CommonClosureWeilDeligne.inertia F (base F))).rank) :
    fullExponent C A P hs = fullExponent C A.dual (dualPresentation P) hs := by
  have hr : A.dual.rank = A.rank := Subspace.dual_finrank_eq
  have hi : (WeilDeligne.inertiaRepresentation A.dual (CommonClosureWeilDeligne.inertia F (base F))).rank =
      (WeilDeligne.inertiaRepresentation A (CommonClosureWeilDeligne.inertia F (base F))).rank :=
    dualPresentation_inertia P hs
  unfold fullExponent
  rw [WeilDeligne.conductorCorrection_eq_rank_sub, WeilDeligne.conductorCorrection_eq_rank_sub,
    hr, hi, hk]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (dualPresentation_artin P hs).symm rfl) rfl

/-- The opposite pair may be given in any model equivalent to the dual.
The matrix comparison also supplies the kernel dimension needed for the
monodromy correction. -/
theorem ReflectedPair.of_dual (hA : A.toFiniteRepresentation.IsContinuous)
    (hB : B.toFiniteRepresentation.IsContinuous) (i : WeilDeligneRepresentation.Equiv A.dual B)
    (hf : ConjugateMatrices
      (WeilDeligne.kernelOperator A (CommonClosureWeilDeligne.inertia F (base F)) C.Φ.val)
      (WeilDeligne.kernelOperator B (CommonClosureWeilDeligne.inertia F (base F)) C.Φ.val)) :
    ReflectedPair C A B hA hB where
  euler s := by rw [pairL_reflection (A := A) (B := B) (Φ := C.Φ) hf, Complex.norm_conj]
  epsilon s := by
    have hd : A.dual.toFiniteRepresentation.IsContinuous :=
      (FiniteRepresentation.isContinuous_dual_iff _).mpr hA
    let P : Presentation.{u,v} F A.toFiniteRepresentation := chosenInertiaPresentation F _
      (FiniteRepresentation.isContinuous_restrict _ (baseInclusion F).continuous hA)
    have hs := weilInertiaRestriction_surjective F P.extension
    let I := CommonClosureWeilDeligne.inertia F (base F)
    have hk : (A.inertiaKernelRepresentation I).rank = (A.dual.inertiaKernelRepresentation I).rank := by
      refine Eq.trans ?_ (FiniteRepresentation.rank_eq_of_equiv (WeilDeligne.kernelEquiv I i)).symm
      obtain ⟨n, b, c, _⟩ := hf
      exact (b.equiv c (Equiv.refl _)).finrank_eq
    have he := fullExponent_dual (A := A) C P hs hk
    rw [← conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε _ C.ψ C.μ.val hd hB i,
        ← conditionalEpsilonValue_eq_of_equiv F C.e C.ε C.hε _ C.ψ C.μ.val hd hB i,
        epsilon_shift_ratio C A.dual hd (dualPresentation P) hs,
        epsilon_shift_ratio C A hA P hs, he]
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
