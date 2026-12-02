import Langlands.Geometry.Building.KPUnramifiedApartmentLift
import Langlands.Geometry.Building.IntegerValuationBuildingComparison
import Langlands.Geometry.Building.ValuationBuildingChartIso

/-! # Transport of lifted apartment points under a rational automorphism -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B B' : BuildingData F H)

/-- The point `x'` in the apartment of `B'` represents the image of the point `x`
under `f`. The additional inner automorphism matches the two split tori for the
apartment comparison, and the same conjugating element acts on the target point. -/
def AutomorphismMapsPoint (f : H ≅ H) (x : B.Apartment) (x' : B'.Apartment) : Prop :=
  ∃ (g : rationalPoints H) (e : B.S ≅ B'.S)
    (he : B.i ≫ (f ≪≫ H.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ B'.i),
    B.buildingComparison B' e (f ≪≫ H.innerIso g) he (B.apartmentMap x) =
      g • B'.apartmentMap x'

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G)

/-- The equality `θ([x]) = [x']` expressed by the chart formula for an automorphism
of the reduced building. -/
def AutomorphismMapsPoint (θ : G ≅ G) (x x' : P.Apartment) : Prop :=
  ∃ (c : rationalPoints G) (e : P.Apartment ≃ᵃ[ℝ] P.Apartment)
    (Φ : P.ReducedBuilding ≃ P.ReducedBuilding),
    KPApartmentData.IsChartIso P.apartment P.apartment (rationalPoints.map θ.hom) c e Φ ∧
      Φ (P.apartmentMap x) = P.apartmentMap x'

private instance : IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

/-- The unramified transport relation for a pair of special-torus apartment lifts. -/
def AutomorphismMapsLiftedPoint (θ : G ≅ G) (x x' : P.Apartment)
    {t t' : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) (L' : t'.ApartmentLift) : Prop :=
  L.buildingData.AutomorphismMapsPoint L'.buildingData
    ((GroupScheme.baseChange (algebraBaseMap F (UnramifiedClosure F))).mapIso θ) (L.e x) (L'.e x')

end ParahoricBuildingData

/-- Transport in the fixed building of the maximal unramified extension respects
scalar extension of rational automorphisms and every pair of apartment lifts. -/
def MoyPrasadUnramifiedLiftTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G), P.SatisfiesApartmentAxioms →
    ∀ (θ : G ≅ G) (x x' : P.Apartment), P.AutomorphismMapsPoint θ x x' →
    ∀ (t t' : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) (L' : t'.ApartmentLift),
      P.AutomorphismMapsLiftedPoint θ x x' L L'

end Langlands.Geometry.Building
