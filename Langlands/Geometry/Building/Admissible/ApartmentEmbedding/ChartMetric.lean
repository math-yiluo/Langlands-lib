import Langlands.Geometry.Building.Admissible.ApartmentEmbeddingStatement
import Langlands.Geometry.Building.MetricRealizationProof
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building.ApartmentEmbedding

attribute [local instance] ValuationBuildingData.metricRootFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace
  ValuationBuildingData.apartmentMetricSpace ValuationBuildingData.apartmentNormedAddTorsor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]

/-- A metric on the reduced building that is nonpositively curved, invariant under the group
and restricts to the apartment metric on every translated apartment. -/
structure IsChartMetric (B : ValuationBuildingData M) (m : MetricSpace B.ReducedBuilding) :
    Prop where
  nonpositivelyCurved : @Metric.KP.IsNonpositivelyCurved B.ReducedBuilding m
  smul : ∀ (g : rationalPoints M) (x y : B.ReducedBuilding),
    @dist _ m.toDist (g • x) (g • y) = @dist _ m.toDist x y
  smul_apartmentMap : ∀ (g : rationalPoints M) (a b : B.Apartment),
    @dist _ m.toDist (g • B.apartmentMap a) (g • B.apartmentMap b) = dist a b

/-- Under the group axioms of a KP building datum, the reduced building carries a chart metric:
the glued distance of the building's polysimplicial realization and its apartment retractions. -/
theorem exists_chartMetric (D : KPBuildingDatum M) (hD : D.SatisfiesGroupAxioms) :
    ∃ m : MetricSpace D.base.ReducedBuilding, IsChartMetric D.base.toValuationBuildingData m := by
  have hR := hD.building
  have hAx := hD.affineRootSystem.apartmentAxioms
  have hA := hD.affineRootSystem.compatibleApartmentFacets
  have hTits := hD.titsSystem
  have hΨ := hAx.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
  obtain ⟨y, hy, -⟩ := hΨ.exists_regularPoint_closure (Classical.arbitrary D.base.Apartment)
  obtain ⟨W, _, π, Sgen, hTy⟩ := hTits _ ⟨y, hy, rfl⟩
  have hN := hR.normalizerApartmentStabilizer
  have hK := hR.isBuilding
  let d := D.base.toValuationBuildingData.buildingDist D.realization hK
  have hd : D.base.toValuationBuildingData.IsRetractionBuildingDistance d :=
    { smul := D.base.buildingDist_smul hAx hN hA hTy D.realization hK
      apartmentMap := D.base.buildingDist_apartmentMap hAx hN hA hTy D.realization hK
      exists_retraction := D.base.exists_apartmentRetraction
        (D.realization.hasCommonApartmentWith_of_isBuilding hK) hAx hN hA hTits
        (D.base.buildingDist_translatedApartmentMap hAx hN hA hTy D.realization hK) }
  have hglue := hd.isRetractionGluedDistance
    (D.realization.hasCommonApartmentWith_of_isBuilding hK)
  exact ⟨hglue.metricSpace, hglue.isNonpositivelyCurved, hd.smul, hd.smul_apartmentMap⟩

end Langlands.Geometry.Building.ApartmentEmbedding
