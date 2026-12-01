import Langlands.Correspondence.Laumon.FourierRankComparisons
import Langlands.Correspondence.Laumon.FourierLissityReduction
import WeilConjectures.PointCountFiber

/-!
# Points of the affine line under rational points of a constant field extension

For finite fields `k ⊂ k₁` and `a₁ ∈ k₁`, the point `fourierBaseChangePoint k k₁ a₁` of
`A = 𝔸¹_k` under the rational point `a₁` of `A_{k₁}` is closed, the reflection `x ↦ -x` sends it
to the point under `-a₁` and fixes the origin, and at most `[κ(x) : k]` elements of `k₁` lie
over a closed point `x` of `A`. The theorem `fourierBaseChangePoints` proves
`FourierBaseChangePointsStatement`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section Points

variable (k : Type u) [Field k]

/-- The rational point `a₁` of `A_{k₁}` followed by the base change map `A_{k₁} → A` is the
`k₁`-valued point of `A` with coordinate `a₁`. -/
theorem rationalPointHom_comp_fourierLineBaseChange (k₁ : Type u) [Field k₁] [Algebra k k₁]
    (a₁ : k₁) :
    rationalPointHom k₁ a₁ ≫ fourierLineBaseChange k k₁ =
      ((AffineSpace.fieldPointsEquiv k k₁).symm a₁).1 := by
  change AffineSpace.homOfVector (𝟙 (Spec (.of k₁)))
      (fun _ ↦ (Scheme.ΓSpecIso (.of k₁)).inv.hom a₁) ≫
    AffineSpace.map PUnit.{u + 1} (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) = _
  rw [AffineSpace.homOfVector_map, Category.id_comp]
  rfl

/-- The point of `A` under `a₁` is the image of the closed point of `Spec k₁` under the
`k₁`-valued point of `A` with coordinate `a₁`. -/
theorem fourierBaseChangePoint_eq_base (k₁ : Type u) [Field k₁] [Algebra k k₁] (a₁ : k₁) :
    fourierBaseChangePoint k k₁ a₁ =
      ((AffineSpace.fieldPointsEquiv k k₁).symm a₁).1.base (IsLocalRing.closedPoint k₁) := by
  rw [← rationalPointHom_comp_fourierLineBaseChange]
  rfl

/-- The reflection of `A` composed with the `k₁`-valued point with coordinate `a₁` is the
`k₁`-valued point with coordinate `-a₁`. -/
theorem fieldPointsEquiv_symm_comp_neg (k₁ : Type u) [Field k₁] [Algebra k k₁] (a₁ : k₁) :
    ((AffineSpace.fieldPointsEquiv k k₁).symm a₁).1 ≫ affineLine.neg k =
      ((AffineSpace.fieldPointsEquiv k k₁).symm (-a₁)).1 := by
  refine AffineSpace.hom_ext ?_ fun i ↦ ?_
  · rw [Category.assoc, affineLine.neg, AffineSpace.neg_over]
    rw [((AffineSpace.fieldPointsEquiv k k₁).symm a₁).2,
      ((AffineSpace.fieldPointsEquiv k k₁).symm (-a₁)).2]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, affineLine.neg,
      AffineSpace.neg_appTop_coord, map_neg]
    change -(AffineSpace.homOfVector _ _).appTop _ = (AffineSpace.homOfVector _ _).appTop _
    rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
    exact (map_neg _ _).symm

/-- The reflection maps the point of `A` under `a₁` to the point under `-a₁`. -/
theorem fourierNegation_base_fourierBaseChangePoint (k₁ : Type u) [Field k₁] [Algebra k k₁]
    (a₁ : k₁) :
    (fourierNegation k).left.base (fourierBaseChangePoint k k₁ a₁) =
      fourierBaseChangePoint k k₁ (-a₁) := by
  rw [fourierBaseChangePoint_eq_base, fourierBaseChangePoint_eq_base,
    ← fieldPointsEquiv_symm_comp_neg]
  rfl

/-- The reflection fixes the origin of `A`. -/
theorem fourierNegation_base_fourierPoint_zero :
    (fourierNegation k).left.base (fourierPoint k 0) = fourierPoint k 0 := by
  have h : rationalPointHom k 0 ≫ affineLine.neg k = rationalPointHom k 0 := by
    have h0 : rationalPointHom k 0 = AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of k)) := by
      rw [rationalPointHom, AffineSpace.zeroSection, map_zero]
      rfl
    rw [h0, affineLine.neg, AffineSpace.zeroSection_comp_neg]
  change (rationalPointHom k 0 ≫ affineLine.neg k).base _ = _
  rw [h]
  rfl

/-- At most `[κ(x) : k]` elements of `k₁` lie over a point `x` of `A` with finite residue
field. -/
theorem ncard_fourierBaseChangePoint_eq_le (k₁ : Type u) [Field k₁] [Finite k₁] [Algebra k k₁]
    (x : (fourierLine k).left.finitePoints) :
    Set.ncard {a₁ : k₁ | fourierBaseChangePoint k k₁ a₁ = x.1} ≤
      (fourierLine k).hom.degreeOver x.1 := by
  let f := 𝔸(PUnit.{u + 1}; Spec (.of k)) ↘ Spec (.of k)
  let F : {a₁ : k₁ | fourierBaseChangePoint k k₁ a₁ = x.1} →
      {p : f.fieldPoints k₁ // p.1.base (IsLocalRing.closedPoint k₁) = x.1} := fun a ↦
    ⟨(AffineSpace.fieldPointsEquiv k k₁).symm a.1,
      (fourierBaseChangePoint_eq_base k k₁ a.1).symm.trans a.2⟩
  have : Finite (f.fieldPoints k₁) :=
    Finite.of_equiv _ (AffineSpace.fieldPointsEquiv k k₁).symm
  have hF : Function.Injective F := fun a b h ↦ by
    have h' := congrArg (fun p ↦ p.1) h
    exact Subtype.ext ((AffineSpace.fieldPointsEquiv k k₁).symm.injective h')
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_le_card_of_injective F hF).trans
    (f.card_fieldPoints_base_eq_le k₁ x.2)

end Points

/-- **Points of `A` under rational points of `A_{k₁}`**: `FourierBaseChangePointsStatement`. -/
theorem fourierBaseChangePoints : FourierBaseChangePointsStatement.{u} := by
  intro k _ _
  refine ⟨fun k₁ _ _ _ a₁ ↦ ⟨fourierBaseChangePoint_mem_finitePoints k k₁ a₁,
    fourierNegation_base_fourierBaseChangePoint k k₁ a₁⟩,
    fourierNegation_base_fourierPoint_zero k, fun k₁ _ _ _ x ↦ ?_⟩
  exact ncard_fourierBaseChangePoint_eq_le k k₁ x

end Langlands.Henniart.Laumon
