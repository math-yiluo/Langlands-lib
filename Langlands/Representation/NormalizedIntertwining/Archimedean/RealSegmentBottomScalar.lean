import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentLowestCoefficient
/-! # Infinitesimal action on the bottom exterior quotient -/
set_option autoImplicit false

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Automorphic.ComplexPlaceParameter

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open VoganThetaParabolic
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m : ℕ} (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (S T : TranslationSubset n p)
local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "v₀" => (fun _ : Fin m => (S, T))
variable (he : ∀ a, e (σ a) = -e a)
  (hProjection : ∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))
local notation "Y" => realSegmentBottomLayer (m := m) e σ hσ Q hQ S T he hProjection

/-- For disjoint strict bottom and top subsets the quotient line has the
trace difference differential, with the ordinary subset contributing positively. -/
def RealSegmentBottomScalarStatement : Prop :=
  Disjoint S.val T.val → (∀ i ∈ S.val, ∀ j ∉ S.val, e i < e j) →
  (∀ i ∈ T.val, ∀ j ∉ T.val, e j < e i) →
  Nonempty ((Y).Space ≃ₗ[ℂ] ℂ) ∧ ∀ X : Q.lie, ∀ y : (Y).Space,
    (Y).lieAction X y = realSegmentExtremalLieScalar (m := m) σ hσ S T X.val • y

set_option maxHeartbeats 1800000 in
theorem realSegmentBottomScalar :
    RealSegmentBottomScalarStatement (m := m) e σ hσ Q hQ S T he hProjection := by
  intro hST hS hT
  obtain ⟨hdim,f,hf,_,hker⟩ := realSegmentLowestCoefficient (m := m) e σ hσ Q hQ S T he
    hProjection hS hT
  let x := translationExtremalVector m S T
  have hne : f x ≠ 0 := by
    intro h
    have hx : x ∈ LinearMap.ker f := h
    rw [hker] at hx
    change x v₀ = 0 at hx
    simp [x, translationExtremalVector, translationCoordinates] at hx
  constructor
  · let j := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (f x)
    refine ⟨(LinearEquiv.ofBijective j ⟨?_, ?_⟩).symm⟩
    · exact fun a b h => smul_left_injective ℂ hne h
    · exact fun y => exists_smul_eq_of_finrank_eq_one hdim hne y
  intro X y
  let Z := Q.leviToLie (Q.projection X)
  have hδ : Q.projection (X - Z) = 0 := by
    rw [map_sub, show Q.projection Z = Q.projection X from Q.projectionOnLevi _, sub_self]
  have hz := (realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection
    (realSegmentConstantHeight e S T m)).1 _ hδ y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hz
  have hmat : glRealPairedLieMatrix σ hσ Z.val =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val) := hProjection X
  have hgrade (i j : Fin n) (h : glRealPairedLieMatrix σ hσ Z.val i j ≠ 0) :
      translationExtremalGrade S T j ≤ translationExtremalGrade S T i := by
    have heq : e i = e j := by
      by_contra hne'
      simp [hmat,blockDiagonalPart_apply,hne'] at h
    have hs : i ∈ S.val ↔ j ∈ S.val :=
      ⟨fun hi => Classical.byContradiction fun hj => heq.not_lt (hS i hi j hj),
       fun hj => Classical.byContradiction fun hi => heq.symm.not_lt (hS j hj i hi)⟩
    have ht : i ∈ T.val ↔ j ∈ T.val :=
      ⟨fun hi => Classical.byContradiction fun hj => heq.symm.not_lt (hT i hi j hj),
       fun hj => Classical.byContradiction fun hi => heq.not_lt (hT j hj i hi)⟩
    simp [translationExtremalGrade,hs,ht]
  have hX : (F).lieAction Z x = realSegmentExtremalLieScalar (m := m) σ hσ S T X.val • x := by
    have h := realSegmentTranslationParabolicLine n p m σ hσ S T hST Z.val hgrade
    simp only [hmat,blockDiagonalPart_apply] at h
    exact h
  rw [hz]
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hne y
  have hi : (Y).lieAction Z (f x) = f ((F).lieAction Z x) := (hf.2 Z x).symm
  rw [map_smul, hi, hX, map_smul, smul_comm]

end Langlands.NormalizedIntertwining.Archimedean
