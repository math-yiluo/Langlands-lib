import Langlands.Stabilization.Spectral.CasimirTraceGram
import Langlands.GroupScheme.MatrixRepresentation.SplitTorusCharacterDecomposition
import Langlands.GroupScheme.MatrixRepresentation.CharacterDifferential
import Langlands.GroupScheme.Lie.AffineBracketMatrix

/-! # Matrix weights of cocharacter directions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Matrix Langlands.GroupScheme.Lie.FieldLie
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.MatrixRepresentation

namespace Langlands.Stabilization.Spectral.CartanCasimir

variable {I : Type} [Fintype I] [DecidableEq I]

section Algebraic

variable {k : Type*} [Field k]
  {G : Langlands.GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

theorem cocharacter_integral (ρ : MatrixRepresentation G I)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) :
    (⨆ m : ℤ, Module.End.eigenspace (ρ.kernelDifferential k (cocharacterLieVector χ)).toLin' (m : k)) =
      ⊤ := by
  classical
  apply top_unique
  rw [← iSup_characterSpace_eq_top_of_isSplitTorus isSplitTorus_gm (ρ.restrict χ)]
  refine iSup_le fun ψ => ?_
  obtain ⟨m, hm⟩ := Gm.powerHom_surjective k
    (rationalCharacters.equivCharacterLattice (Gm (Spec (CommRingCat.of k))) ψ)
  refine le_iSup_of_le m ?_
  intro x hx
  have hs : characterTangentScalar ψ (gmInfinitesimal 1) = (m : k) := by
    have he := characterValue_powerHom_gmInfinitesimal (k := k) m
    rw [hm] at he
    exact congrArg (fun u : (DualNumber k)ˣ => (u : DualNumber k).snd) he
  have he := tangentMatrix_mulVec_of_mem_characterSpace (ρ.restrict χ) ψ hx (gmInfinitesimal 1)
  rw [hs, tangentMatrix_restrict] at he
  exact Module.End.mem_eigenspace_iff.mpr he

end Algebraic

local notation "K" => (ULift ℂ : Type)

variable {G : Langlands.GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (ρ : MatrixRepresentation G I)

/-- The matrix differential expressed over the coefficient field of
the complexified archimedean Lie algebra. -/
def complexMatrix (x : Additive (lieKernel G K)) : Matrix I I ℂ :=
  (ρ.kernelDifferential K x).map ULift.ringEquiv.toRingHom

theorem complexMatrix_commute {x y : Additive (lieKernel G K)} (h : ⁅x, y⁆ = 0) :
    Commute (complexMatrix ρ x) (complexMatrix ρ y) := by
  have hc : Commute (ρ.kernelDifferential K x) (ρ.kernelDifferential K y) := by
    apply sub_eq_zero.mp
    rw [← kernelDifferential_commutator, h, map_zero]
  exact hc.map (ULift.ringEquiv.toRingHom.mapMatrix)

theorem realWeights_cocharacter (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) :
    RealWeights (complexMatrix ρ (cocharacterLieVector χ)).toLin' := by
  let f : K →+* ℂ := ULift.ringEquiv.toRingHom
  let T := ρ.kernelDifferential K (cocharacterLieVector χ)
  let U := ⨆ r : ℝ, Module.End.eigenspace (T.map f).toLin' (r : ℂ)
  let S : Submodule K (I → K) :=
    { carrier := {x | f ∘ x ∈ U}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change f ∘ (x + y) ∈ U
        rw [show f ∘ (x + y) = f ∘ x + f ∘ y from funext fun i => map_add f (x i) (y i)]
        exact U.add_mem hx hy
      smul_mem' := fun a x hx => by
        change f ∘ (a • x) ∈ U
        rw [show f ∘ (a • x) = f a • (f ∘ x) from funext fun i => map_mul f a (x i)]
        exact U.smul_mem _ hx }
  have ht : ⊤ ≤ S := by
    rw [← cocharacter_integral ρ χ]
    refine iSup_le fun m x hx => ?_
    have he : T *ᵥ x = (m : K) • x := Module.End.mem_eigenspace_iff.mp hx
    change f ∘ x ∈ U
    apply Submodule.mem_iSup_of_mem (m : ℝ)
    apply Module.End.mem_eigenspace_iff.mpr
    funext i
    change (T.map f *ᵥ (f ∘ x)) i = ((m : ℝ) : ℂ) * f (x i)
    rw [← f.map_mulVec, he, Pi.smul_apply, smul_eq_mul, map_mul, map_intCast, Complex.ofReal_intCast]
  apply top_unique
  intro x _
  exact ht (Submodule.mem_top (x := fun i => ULift.up (x i)))

end Langlands.Stabilization.Spectral.CartanCasimir
