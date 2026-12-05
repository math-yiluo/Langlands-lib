import Langlands.Correspondence.Laumon.LocalFourierGlobalMonodromyInputs
import Langlands.Correspondence.Laumon.LocalFourierInfinityFactors
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof

/-!
# The singular points of `𝔾_m` at `∞'`

The special fibre `D × s̄` of the Fourier chart at `∞'` is the projective line `D = ℙ¹_k` base
changed to the geometric point `s̄ = Spec k̄`. A geometric point of it outside `𝔾_m × s̄` lies over
a point of `D − 𝔾_m = {0, ∞}`, and since `0` and `∞` are `k`-rational, the fibre of `D × s̄ → D`
over each of them is the single point `s̄`. Hence the singular points of `𝔾_m` at `∞'` are the
images of the closed pairs `(0, ∞')` and `(∞, ∞')`. This module proves
`InfiniteFourierGmSingularPointsStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

section Fibre

/-- Let `D = X ×_B P` be a pullback over a scheme `P` with a single point, and `s` a section of
`X → B`. Two points of `D` whose images in `X` both equal `s b` are equal: the base change of `s`
is a morphism `P → D` whose image is the whole fibre of `D → X` over `s b`. -/
theorem eq_of_isPullback_of_section {D X B P : Scheme.{u}} {t : D ⟶ X} {q : D ⟶ P}
    {π : X ⟶ B} {g : P ⟶ B} (h : IsPullback t q π g) [Subsingleton ↥P] (s : B ⟶ X)
    (hs : s ≫ π = 𝟙 B) {z z' : D} {b : B} (hz : t z = s b) (hz' : t z' = s b) : z = z' := by
  let s' : P ⟶ D := h.lift (g ≫ s) (𝟙 P)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have htop : IsPullback g s' s t := by
    refine IsPullback.of_bot ?_ (h.lift_fst _ _ _).symm h
    rw [h.lift_snd, hs]
    exact IsPullback.id_vert g
  obtain ⟨c, -, hc⟩ := Scheme.exists_preimage_of_isPullback htop b z hz.symm
  obtain ⟨c', -, hc'⟩ := Scheme.exists_preimage_of_isPullback htop b z' hz'.symm
  rw [← hc, ← hc', Subsingleton.elim c c']

end Fibre

section Points

variable (k : Type u) [Field k]

local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "ι" => endStrictRingHom k
local notation "f" => fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
local notation "ρ" => Spec.map (CommRingCat.ofHom (strictResidueBaseHom k))

private theorem specField_point_eq (y y' : Spec (.of k)) : y = y' :=
  let uniq := @PrimeSpectrum.instUnique k _
  (uniq.uniq y).trans (uniq.uniq y').symm

/-- A point of `D = ℙ¹_k` outside `𝔾_m` is `0` or `∞`. -/
theorem eq_endProjectivePoint_of_not_mem_range_gmOpen (w : ProjectiveLine (Spec (.of k)))
    (hw : w ∉ Set.range ((gmOpen k).ι ≫ (fourierDualChart k).left).base) :
    w = endProjectivePoint k .zero ∨ w = endProjectivePoint k .infinity := by
  by_cases h : w ∈ ((ProjectiveLine.affineChart (Spec (.of k))).opensRange :
      Set (ProjectiveLine (Spec (.of k))))
  · left
    obtain ⟨a, rfl⟩ : w ∈ Set.range (ProjectiveLine.affineChart (Spec (.of k))).base := h
    have ha : a ∉ gmOpen k := fun ha => hw ⟨⟨a, ha⟩, rfl⟩
    have h0 : endTraitToChart k .zero (IsLocalRing.closedPoint (endRing k)) ∉ gmOpen k :=
      endTraitToChart_closedPoint_not_mem_basicOpen k .zero
    have e := (eq_fourierPoint_zero_of_not_mem_gmOpen k a ha).trans
      (eq_fourierPoint_zero_of_not_mem_gmOpen k _ h0).symm
    change ProjectiveLine.affineChart (Spec (.of k)) a =
      ProjectiveLine.affineChart (Spec (.of k))
        (endTraitToChart k .zero (IsLocalRing.closedPoint (endRing k)))
    rw [e]
  · right
    have h' : w ∈ Set.range (ProjectiveLine.infinity (Spec (.of k))).base := by
      rw [ProjectiveLine.range_infinity]
      exact h
    obtain ⟨y, rfl⟩ := h'
    rw [endProjectivePoint_infinity, specField_point_eq k y (IsLocalRing.closedPoint k)]

/-- The point `0` of `D` lies on the rational section `Spec k → D` through `0`. -/
private theorem endProjectivePoint_zero_eq_section (y : Spec (.of k)) :
    endProjectivePoint k .zero = (endClosedPoint k ≫ endTraitToProjectiveLine k .zero) y := by
  rw [Scheme.Hom.comp_apply, endClosedPoint_eq_closedPoint]

/-- The point `∞` of `D` lies on the section at infinity. -/
private theorem endProjectivePoint_infinity_eq_section (y : Spec (.of k)) :
    endProjectivePoint k .infinity = ProjectiveLine.infinity (Spec (.of k)) y := by
  rw [endProjectivePoint_infinity, specField_point_eq k y (IsLocalRing.closedPoint k)]

/-- Two points of the special fibre `D × s̄` over the same `k`-rational point of `D` are equal. -/
theorem eq_of_infiniteFourierSpecialToSource_eq_section (s : Spec (.of k) ⟶
      ProjectiveLine (Spec (.of k))) (hs : s ≫ ProjectiveLine (Spec (.of k)) ↘ Spec (.of k) = 𝟙 _)
    {z z' : fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k)}
    {y : Spec (.of k)} (hz : infiniteFourierSpecialToSource k z = s y)
    (hz' : infiniteFourierSpecialToSource k z' = s y) : z = z' :=
  have := subsingleton_strictResidueSpec k
  eq_of_isPullback_of_section (isPullback_infiniteFourierSpecialToSource k) s hs hz hz'

end Points

/-- **The singular points of `𝔾_m` at `∞'`.** The image of the closed pair `(0, ∞')` lies
outside `𝔾_m × s̄`, and every singular point of `𝔾_m` at `∞'` is the image of `(0, ∞')` or of
`(∞, ∞')`. -/
theorem infiniteFourierGmSingularPoints : InfiniteFourierGmSingularPointsStatement.{u} := by
  intro k _ _
  refine ⟨(gmOriginSingularPoint k).2.2, fun x => ?_⟩
  let := (isField_strictResidueRing (k := k)).toField
  let y : Spec (.of (strictResidueRing k)) := IsLocalRing.closedPoint (strictResidueRing k)
  let e := infiniteFourierSingularPointsEquiv k (gmOpen k) (gmOpen_nonempty_points k)
  have hw : infiniteFourierSpecialToSource k (x.1 y) ∉
      Set.range ((gmOpen k).ι ≫ (fourierDualChart k).left).base := x.2.2 y
  rcases eq_endProjectivePoint_of_not_mem_range_gmOpen k _ hw with h | h
  · left
    have hz : x.1 y = (gmOriginSingularPoint k).1 y :=
      eq_of_infiniteFourierSpecialToSource_eq_section k
        (endClosedPoint k ≫ endTraitToProjectiveLine k .zero)
        (by rw [Category.assoc, endTraitToProjectiveLine_over, endClosedPoint_base])
        (y := IsLocalRing.closedPoint k)
        (h.trans (endProjectivePoint_zero_eq_section k _))
        ((infiniteFourierSpecialToSource_globalStrictPoint_zeroInfinity k y).trans
          (endProjectivePoint_zero_eq_section k _))
    have hx : x = gmOriginSingularPoint k := e.injective (Subtype.ext hz)
    exact congrArg Subtype.val hx
  · right
    have hz : x.1 y = (gmInfinitySingularPoint k).1 y :=
      eq_of_infiniteFourierSpecialToSource_eq_section k
        (ProjectiveLine.infinity (Spec (.of k))) ProjectiveLine.infinity_over
        (y := IsLocalRing.closedPoint k)
        (h.trans (endProjectivePoint_infinity_eq_section k _))
        ((infiniteFourierSpecialToSource_globalStrictPoint_infinityInfinity k y).trans
          (endProjectivePoint_infinity_eq_section k _))
    have hx : x = gmInfinitySingularPoint k := e.injective (Subtype.ext hz)
    exact congrArg Subtype.val hx

end Langlands.Henniart.Laumon
