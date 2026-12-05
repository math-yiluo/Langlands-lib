import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransport
import Langlands.Geometry.Building.TameDescent.FixedPointMoyPrasadStability
import Langlands.Geometry.Building.ValuationBuildingChartIsoTransport

/-! # Point transport when the split tori match -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B B' : BuildingData F H)

set_option maxHeartbeats 600000 in
/-- If the automorphism already matches the split tori, the transported apartment point
is obtained by the corresponding affine comparison. -/
theorem apartmentComparison_eq_of_automorphismMapsPoint
    {θ : H ≅ H} {x : B.Apartment} {x' : B'.Apartment}
    (e : B.S ≅ B'.S) (he : B.i ≫ θ.hom = CommGroupScheme.groupHom e.hom ≫ B'.i)
    (hθ : B.AutomorphismMapsPoint B' θ x x') :
    B.apartmentComparison B' e θ he x = x' := by
  obtain ⟨g, e', he', hx⟩ := hθ
  have hchart : B.apartment.IsChartIso B'.apartment (rationalPoints.map θ.hom) 1
      (B.apartmentComparison B' e θ he) (B.buildingComparison B' e θ he) := by
    refine ⟨?_, B.transportedRoots_apartmentComparison B' e θ he⟩
    intro z y
    change B.buildingComparison B' e θ he (z • B.apartmentMap y) =
      (rationalPoints.map θ.hom z * 1) • B'.apartmentMap (B.apartmentComparison B' e θ he y)
    rw [B.buildingComparison_smul, B.buildingComparison_apartmentMap, mul_one]
  have hcomp := hchart.trans (KPApartmentData.IsChartIso.smul B'.apartment g)
  have hmap : (MulAut.conj g).toMonoidHom.comp (rationalPoints.map θ.hom) =
      rationalPoints.map (θ ≪≫ H.innerIso g).hom := by
    rw [← rationalPoints_map_innerIso, Iso.trans_hom]
    apply MonoidHom.ext
    intro z
    exact (rationalPoints.map_comp_apply θ.hom (H.innerIso g).hom z).symm
  rw [hmap] at hcomp
  have hcomp' := isChartIso_eq_buildingComparison B B' e' (θ ≪≫ H.innerIso g) he' hcomp
  rw [← hcomp', Equiv.trans_apply] at hx
  apply B'.apartment.apartmentMap_injective B'.isConnectedReductive B'.isMaximalSplitTorus
  change B'.apartmentMap (B.apartmentComparison B' e θ he x) = B'.apartmentMap x'
  rw [← B.buildingComparison_apartmentMap B' e θ he x]
  exact smul_left_cancel g hx

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
