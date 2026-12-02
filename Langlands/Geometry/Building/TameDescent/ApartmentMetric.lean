import Langlands.Geometry.Building.MetricRealizationProof
import Langlands.Geometry.Building.ValuationBuildingApartmentCharts
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof

/-! # The root metric and affine segments in building apartments -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

namespace KPBuildingAssignment

variable {𝔅 : KPBuildingAssignment.{u}} {F : Type u}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {hG : IsConnectedReductive G}

set_option maxHeartbeats 1200000 in
/-- The retraction construction supplies a complete NPC realization whose translated
apartment charts are isometries for the Euclidean root metric. -/
def IsAvailableFor.rootMetricRealization (h : 𝔅.IsAvailableFor F G hG) :
    {R : (𝔅.buildingData F G hG).MetricRealization //
      ∀ g, letI := R.metric; Isometry ((𝔅.buildingData F G hG).translatedApartmentMap g)} := by
  let D := 𝔅.datum F G hG
  let P := D.base
  let B := P.toValuationBuildingData
  let hBuilding := h.existenceOfBuilding.building
  let hCommon := D.realization.hasCommonApartmentWith_of_isBuilding hBuilding.isBuilding
  let hA := h.affineRootSystem.apartmentAxioms
  let hC := h.affineRootSystem.compatibleApartmentFacets
  let hN := hBuilding.normalizerApartmentStabilizer
  let distBuilding := B.buildingDist D.realization hBuilding.isBuilding
  have hd : B.IsRetractionBuildingDistance distBuilding := by
    have hΨ := hA.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
    obtain ⟨y, hy, -⟩ := hΨ.exists_regularPoint_closure (Classical.arbitrary P.Apartment)
    obtain ⟨W, _, π, Sgen, hTy⟩ := h.titsSystem _ ⟨y, hy, rfl⟩
    exact
      { smul := P.buildingDist_smul hA hN hC hTy D.realization hBuilding.isBuilding
        apartmentMap := P.buildingDist_apartmentMap hA hN hC hTy D.realization
          hBuilding.isBuilding
        exists_retraction := P.exists_apartmentRetraction hCommon hA hN hC h.titsSystem
          (P.buildingDist_translatedApartmentMap hA hN hC hTy D.realization
            hBuilding.isBuilding) }
  let hg := hd.isRetractionGluedDistance hCommon
  letI := hg.metricSpace
  letI : IsIsometricSMul (rationalPoints G) B.ReducedBuilding :=
    ⟨fun g => Isometry.of_dist_eq (hd.smul g)⟩
  letI : CompleteSpace B.ReducedBuilding :=
    ValuationBuildingData.completeSpace_of_isometry_apartmentMap_of_satisfiesApartmentAxioms
      hCommon hA
      (Isometry.of_dist_eq hd.apartmentMap)
  let R : B.MetricRealization :=
    { nonpositivelyCurved := hg.isNonpositivelyCurved
      continuous_orbit := B.continuous_orbit_of_hasBoundedOpenStabilizers h.boundedSubgroups }
  exact ⟨R, fun g => Isometry.of_dist_eq (hd.smul_apartmentMap g)⟩

end KPBuildingAssignment

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {B : ValuationBuildingData G} (R : B.MetricRealization)
  (hR : ∀ g, letI := R.metric; Isometry (B.translatedApartmentMap g))

include hR in
/-- Charts at the same two endpoints give the same parametrized affine segment. -/
theorem translatedApartmentMap_lineMap_eq
    {g h : rationalPoints G} {x y z w : B.Apartment}
    (hx : B.translatedApartmentMap g x = B.translatedApartmentMap h z)
    (hy : B.translatedApartmentMap g y = B.translatedApartmentMap h w)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    B.translatedApartmentMap g (AffineMap.lineMap x y t) =
      B.translatedApartmentMap h (AffineMap.lineMap z w t) := by
  let := R.metric
  have hdist : dist x y = dist z w := by
    rw [← (hR g).dist_eq, hx, hy, (hR h).dist_eq]
  have hleft (a b : B.Apartment) :
      dist a (AffineMap.lineMap a b t) = t * dist a b := by
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
  have hright (a b : B.Apartment) :
      dist (AffineMap.lineMap a b t) b = (1 - t) * dist a b := by
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  apply eq_of_dist_eq_of_dist_add_eq R.nonpositivelyCurved
    (x := B.translatedApartmentMap g x) (y := B.translatedApartmentMap g y)
  · conv_rhs => rw [hx, (hR h).dist_eq, hleft, ← hdist]
    rw [(hR g).dist_eq, hleft]
  · conv_rhs => rw [hy, (hR h).dist_eq, hright, ← hdist]
    rw [(hR g).dist_eq, hright]
  · rw [(hR g).dist_eq, (hR g).dist_eq, (hR g).dist_eq, hleft, hright]
    ring

end ValuationBuildingData

end Langlands.Geometry.Building
