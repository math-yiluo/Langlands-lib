import Langlands.Geometry.Building.KPCentralizerApartmentLiftComparison
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadApartmentIndependenceProof

/-! # Independence of the special-torus lift for `Z(F)_r` (KP §9.8)

Two special-torus lifts of the building of `Z = Z_G(S)` present the same point of the
building of `Z_K` (`centralizerLift_isSameBuildingPoint`), so by apartment independence
(`minimalCongruentMoyPrasadApartmentIndependence`) they give the same group `Z(K)ᵐᶜ_{x,r}`,
and hence the same subgroup `Z(F)_r` of `Z(F)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

private instance centralizerIndependenceExtendedAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) M).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd M.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- **Independence of the lift** (KP §9.8): every special-torus lift of the unique point of
the building of `Z` computes the same subgroup `Z(F)_r`. -/
theorem minimalCongruentCentralizerIndependence :
    MinimalCongruentCentralizerIndependenceStatement.{u} := by
  intro F _ _ _ _ G _ P t L r
  unfold ParahoricBuildingData.minimalCongruentCentralizerPoints
    ParahoricBuildingData.minimalCongruentCentralizerPointsOfLift
  rw [minimalCongruentMoyPrasadApartmentIndependence F _ L.buildingData
    P.centralizerUnramifiedApartmentLift.2.buildingData L.centralizer_isTorus
    P.centralizerUnramifiedApartmentLift.2.centralizer_isTorus _ _
    (ParahoricBuildingData.centralizerLift_isSameBuildingPoint L
      P.centralizerUnramifiedApartmentLift.2) r]

end Langlands.Geometry.Building
