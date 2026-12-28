import Langlands.Endoscopy.CoTempered.FlagLevi
import Langlands.Representation.CentralDefectLengthTwo
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Filtration.MultiplicityTransportProof
import Langlands.Representation.Smooth.Factorization.TwoFactorUniquenessProof
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # The identity piece for the sorted upper induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MainDiagram Induction.BinaryTensor
open Aubert.General GenericIntertwining
open scoped TensorProduct
universe u g r i o l
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace MainDiagram
section
variable {G K M : Type g} [Group G] [Group K] [Group M]
  [TopologicalSpace G] [TopologicalSpace K] [TopologicalSpace M]
  {V Y T U : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
  (R : Representation ℂ G V) {σ : Representation ℂ K Y}
  {τ : Representation ℂ K T} {π : Representation ℂ K U}

/-- Tensor the residual equivalence in the second variable. -/
def keepFirst (b : σ.Equiv τ) : (external R σ).Equiv (external R τ) :=
  Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ V) b.toLinearEquiv) (by
    intro g
    apply TensorProduct.ext'
    intro x y
    have h : b.toLinearEquiv (σ g.2 y) = τ g.2 (b.toLinearEquiv y) :=
      LinearMap.congr_fun (b.isIntertwining' g.2) y
    change R g.1 x ⊗ₜ[ℂ] b.toLinearEquiv (σ g.2 y) = R g.1 x ⊗ₜ[ℂ] τ g.2 (b.toLinearEquiv y)
    rw [h])

/-- Distribute the common ordered product over the two residual summands. -/
def distributeFirst (τ : Representation ℂ K T) (π : Representation ℂ K U) :
    (external R (τ.prod π)).Equiv ((external R τ).prod (external R π)) :=
  Representation.Equiv.mk (TensorProduct.prodRight ℂ ℂ V T U) (by
    intro g
    change (TensorProduct.prodRight ℂ ℂ V T U).toLinearMap ∘ₗ
      TensorProduct.map (R g.1) ((τ g.2).prodMap (π g.2)) =
      ((TensorProduct.map (R g.1) (τ g.2)).prodMap
        (TensorProduct.map (R g.1) (π g.2))) ∘ₗ (TensorProduct.prodRight ℂ ℂ V T U).toLinearMap
    apply TensorProduct.ext'
    intro x y
    simp)

/-- Restrict to the second factor and cancel the first factor as a
nonzero multiplicity space. This uses no admissibility of the complement. -/
theorem recoverSecond (e : M ≃ₜ* (G × K)) (hR : R.IsIrreducible)
    (hτ : τ.IsIrreducible) (hπ : π.IsIrreducible)
    (b : Representation.Equiv ((external R π).comp e.toMonoidHom)
      ((external R τ).comp e.toMonoidHom)) :
    Nonempty (π.Equiv τ) := by
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) R.asModule
  let f : ((Representation.trivial ℂ K V).tprod π).Equiv
      ((Representation.trivial ℂ K V).tprod τ) :=
    Representation.Equiv.mk b.toLinearEquiv (fun k => by
      have hb := b.isIntertwining' (e.symm (1,k))
      change b.toLinearEquiv.toLinearMap ∘ₗ (external R π) (e (e.symm (1,k))) =
        (external R τ) (e (e.symm (1,k))) ∘ₗ b.toLinearEquiv.toLinearMap at hb
      simpa [external, Representation.tprod_apply, Representation.trivial] using hb)
  exact TensorMultiplicity.nonempty_equiv_of_tensor_trivial π τ
    (((Representation.TensorProduct.comm π (Representation.trivial ℂ K V)).trans f).trans
      (Representation.TensorProduct.comm (Representation.trivial ℂ K V) τ))

private def changeFirst (b : σ.Equiv τ) (π : Representation ℂ K U) :
    (σ.prod π).Equiv (τ.prod π) :=
  Representation.Equiv.mk (b.toLinearEquiv.prodCongr (LinearEquiv.refl ℂ U)) (by
    intro k
    apply LinearMap.ext
    rintro ⟨y,u⟩
    exact Prod.ext (LinearMap.congr_fun (b.isIntertwining' k) y) rfl)

private def pullBoth (b : σ.Equiv τ) (e : M →* K) :
    Representation.Equiv (σ.comp e) (τ.comp e) :=
  Representation.Equiv.mk b.toLinearEquiv (fun m => b.isIntertwining' (e m))

/-- The two-coordinate splitting with exactly the given inclusion and projection. -/
def splitResidual (ι : τ.IntertwiningMap σ) (p : σ.IntertwiningMap τ)
    (h : Function.LeftInverse p ι) : (τ.prod p.ker.toRepresentation).Equiv σ := by
  let f : (τ.prod p.ker.toRepresentation).IntertwiningMap σ :=
    { toLinearMap := ι.toLinearMap.coprod p.ker.toSubmodule.subtype
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        rintro ⟨x,y⟩
        change ι (τ g x) + σ g y.val = σ g (ι x + y.val)
        rw [map_add, Representation.IntertwiningMap.isIntertwining _ _ ι] }
  apply f.ofBijective
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨x,y⟩ hxy
    change ι x + y.val = 0 at hxy
    have hy : p y.val = 0 := y.property
    have hx := congrArg p hxy
    rw [map_add, h x, hy, add_zero, map_zero] at hx
    rw [hx, map_zero, zero_add] at hxy
    exact Prod.ext hx (Subtype.ext hxy)
  · intro y
    have hmem : p (y - ι (p y)) = 0 := by rw [map_sub, h _, sub_self]
    exact ⟨(p y, ⟨y - ι (p y), hmem⟩), add_sub_cancel _ _⟩

end
end MainDiagram

section
variable {X : StarData.{u,g,r,i,o}} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
  {ρ : Λ} {H : HNTRealization X S ρ} (E : StarMiddle H)

/-- In even parity the inclusion is already onto. In odd parity, only
length at most two and multiplicity one on the residual group are used. -/
theorem StarMiddle.residual_pieces (odd : ¬Even X.b → repLength E.Y.representation ≤ 2 ∧
    HasJordanHolderMultiplicity E.Y.obj X.τ.obj 1) :
    Nonempty (E.Y.representation.Equiv X.τ.representation) ∨
    ∃ U : Rep.{r} ℂ X.residual.group.X, U.ρ.IsIrreducible ∧
      ¬ Nonempty (U.ρ.Equiv X.τ.representation) ∧
      Nonempty (E.Y.representation.Equiv (X.τ.representation.prod U.ρ)) := by
  by_cases h : Function.Surjective E.ι
  · exact .inl ⟨(E.ι.ofBijective ⟨E.split.injective,h⟩).symm⟩
  obtain ⟨hl,hm⟩ := odd (fun hb => h (E.even hb))
  let K := Rep.of E.pr.ker.toRepresentation
  have hτ : X.τ.representation.IsIrreducible :=
    (X.residual.packet.label X.residual.occ).val.exists_eq.choose_spec.choose
  have hK : Nontrivial E.pr.ker.toSubmodule := by
    by_contra! ht
    apply h
    intro y
    have hmem : E.pr (y - E.ι (E.pr y)) = 0 := by rw [map_sub, E.split _, sub_self]
    have hz : (⟨y - E.ι (E.pr y), hmem⟩ : E.pr.ker.toSubmodule) = 0 := Subsingleton.elim _ _
    exact ⟨E.pr y, (sub_eq_zero.mp (congrArg Subtype.val hz)).symm⟩
  have hi : K.ρ.IsIrreducible := ScalarSubReduction.irreducible_kernel_of_repLength_le_two
    E.pr E.split.surjective hτ hl
  let e := (splitResidual E.ι E.pr E.split).symm
  refine .inr ⟨K, hi, ?_, ⟨e⟩⟩
  intro he
  have h1 := (irreducibleMultiplicity.2 ℂ _ X.τ.obj X.τ.obj hτ 1).mpr
    (.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩)
  have h2 := (irreducibleMultiplicity.2 ℂ _ K X.τ.obj hi 1).mpr (.inl ⟨he,rfl⟩)
  have h12 := jordanHolderProductAdditivity ℂ _ X.τ.obj K X.τ.obj 1 1 h1 h2
  have h3 := (equivJordanHolderMultiplicityTransport ℂ _ E.Y.obj
    (Rep.of (X.τ.representation.prod K.ρ)) X.τ.obj X.τ.obj e (Representation.Equiv.refl _) 1).mp hm
  exact absurd (h3.unique h12) (by decide)

end

namespace MainDiagram.SortedModel.Refined
variable {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G]
  {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {ρ : Λ} {H : HNTRealization X S ρ}
  {middle : StarMiddle H} {Q : Parabolic X.G} (C : middle.model.Refined Q)

/-- The full inducing representation has exactly the required shape for
the open piece of the opposite Jacquet filtration. -/
theorem identity_piece (odd : ¬Even X.b → repLength middle.Y.representation ≤ 2 ∧
    HasJordanHolderMultiplicity middle.Y.obj X.τ.obj 1) :
    Nonempty ((C.S.inside C.π).representation.Equiv C.T.representation) ∨
    ∃ U : Rep.{max g r} ℂ Q.M, U.ρ.IsIrreducible ∧ ¬ Nonempty (U.ρ.Equiv C.T.representation) ∧
      Nonempty ((C.S.inside C.π).representation.Equiv (C.T.representation.prod U.ρ)) := by
  rcases middle.residual_pieces odd with h | ⟨U,hU,hne,⟨d⟩⟩
  · let a := keepFirst H.orderedGL h.some
    exact .inl ⟨(C.large.trans (pullBoth a C.e.toMonoidHom)).trans C.small.symm⟩
  · let B : Representation ℂ Q.M _ := (external H.orderedGL U.ρ).comp C.e.toMonoidHom
    have hi := H.ordered_irreducible
    have hτ : X.τ.representation.IsIrreducible :=
      (X.residual.packet.label X.residual.occ).val.exists_eq.choose_spec.choose
    have hB : B.IsIrreducible :=
      (isIrreducible_comp_continuousMulEquiv_iff (external H.orderedGL U.ρ) C.e).mpr
        (TwoFactorExternalTensor.irreducible H.orderedGL U.ρ fun f =>
          (admissibleSchur_scalarEndomorphism H.orderedGL H.ordered_admissible hi f).exists)
    refine .inr ⟨Rep.of B, hB, ?_, ?_⟩
    · rintro ⟨b⟩
      exact hne (recoverSecond H.orderedGL C.e hi hτ hU (b.trans C.small))
    · let a := (keepFirst H.orderedGL d).trans (distributeFirst H.orderedGL X.τ.representation U.ρ)
      exact ⟨(C.large.trans (pullBoth a C.e.toMonoidHom)).trans (changeFirst C.small.symm B)⟩

end MainDiagram.SortedModel.Refined
end Langlands.Endoscopy.CoTempered
