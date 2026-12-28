import Langlands.Endoscopy.Weighted.CentralResidual
import Langlands.Endoscopy.Weighted.CommonCoverExponential
import Langlands.Endoscopy.Weighted.CoverCentralLie
import Langlands.Endoscopy.Weighted.CoverLieTransfer
import Langlands.Endoscopy.Weighted.ExponentialNaturalityProof
import Langlands.GroupScheme.Rational.TorusDerivedCentralRank

/-! # Rational exponentials modulo the image of the derived cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
open GroupScheme
open scoped GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [CharZero F]
  {G D H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {d : D ⟶ G} {π : H ⟶ D} (hc : IsSimplyConnectedDerivedCover d π)

include hc in
/-- Split a tangent into a central tangent and a tangent from the derived cover.
    The central tangent is fixed on every scheme test. -/
theorem exists_central_difference (X : Space G) :
    ∃ Y : Space H, (∀ Z : Space G, ⁅X - Lie.targetMapLinear (π ≫ d) F Y, Z⁆ = 0) ∧
      Lie.elementCentralizer G (X - Lie.targetMapLinear (π ≫ d) F Y).toMul = ⊤ := by
  obtain ⟨T, t, ht, hprod⟩ := hc.isDerivedSubgroup.exists_maximalCentralRelativeTorus_product
    hc.isConnectedReductive
  have := hc.isConnectedReductive.smooth
  have := hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive.smooth
  have := hc.isSimplyConnectedCover.isSemisimple.isConnectedReductive.isAffineHom
  have := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  have := ht.2.2.1.isAffineHom
  have := ht.2.2.1.smooth
  have : Smooth (T ⊗ D).X.hom := smooth_tensor T.X D.X inferInstance inferInstance
  have : IsAffineHom (T ⊗ D).X.hom := by
    change IsAffineHom (Limits.pullback.fst T.X.hom D.X.hom ≫ T.X.hom)
    have : IsAffineHom (Limits.pullback.fst T.X.hom D.X.hom) :=
      MorphismProperty.pullback_fst _ _ inferInstance
    infer_instance
  obtain ⟨x, rfl⟩ := (bijective hprod).2 X
  obtain ⟨Y, hy⟩ := (bijective hc.isSimplyConnectedCover.isCentralIsogeny).2
    (Lie.targetMapLinear (snd T D) F x)
  refine ⟨Y, ?_⟩
  rw [product_differential ht.2.1, Lie.targetMapLinear_comp, LinearMap.comp_apply, hy,
    add_sub_cancel_right]
  refine ⟨central_differential ht.2.1 _, ?_⟩
  apply Lie.elementCentralizer_eq_top_of_mem_center_lie
  exact ht.2.1 _ (Lie.targetMapLinear (fst T D) F x).toMul.val

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (M : LocalFieldIntegralModel F G) (hM : IsReductive M.group) (hb : WaldspurgerGroupBound F G)
  {X : Space G} {u : rationalPoints G} (hn : IsTopNilpotent G X) (he : IsLieExponential G X u)

include hc hM hb hn he in
/-- Multiply a rational exponential by a rational image of the simply connected
    cover to obtain an integral point of the given reductive model. -/
theorem exists_cover_correction :
    ∃ v : rationalPoints H, u * rationalPoints.map (π ≫ d) v ∈ M.integralPoints := by
  have := hc.isConnectedReductive.smooth
  obtain ⟨Y, hy, hz⟩ := exists_central_difference hc X
  have hneg (Z : Space G) : ⁅-X - Lie.targetMapLinear (π ≫ d) F (-Y), Z⁆ = 0 := by
    rw [map_neg, neg_sub_neg, ← neg_sub, neg_lie, hy, neg_zero]
  obtain ⟨hv, v, he'⟩ := exists_exponential hc.isSimplyConnectedCover.isSimplyConnected hb
    (π ≫ d) (properties hc).1 hneg hn.neg
  let R : CentralResidual G :=
    { X := X, Y := Lie.targetMapLinear (π ≫ d) F (-Y), u := u, v := rationalPoints.map (π ≫ d) v
      first := ⟨hn, he⟩
      second := ⟨hv.map _, he'.map _⟩
      fixed := by rw [map_neg, ← sub_eq_add_neg]; exact hz }
  exact ⟨v, R.integral M hM hb⟩

/-- A choice of rational correction in the derived cover of the group itself. -/
def coverCorrection :
    {v : rationalPoints H // u * rationalPoints.map (π ≫ d) v ∈ M.integralPoints} :=
  Classical.indefiniteDescription _ (exists_cover_correction hc M hM hb hn he)

include hc hM hb hn he in
/-- A character trivial on the hyperspecial and on the derived cover
    is trivial on every rational exponential. -/
theorem character_exponential (χ : rationalPoints G →* ℂˣ)
    (hk : ∀ a ∈ M.integralPoints, χ a = 1)
    (hs : ∀ v : rationalPoints H, χ (rationalPoints.map (π ≫ d) v) = 1) : χ u = 1 := by
  have h := hk _ (coverCorrection hc M hM hb hn he).property
  rwa [map_mul, hs, mul_one] at h

end Langlands.Endoscopy.Weighted.RationalLie.CoverDifferential
