import Langlands.Geometry.Building.KPLieFiltrationOnBuilding
import Langlands.Geometry.Building.KPNilpotentCoset
import Langlands.Geometry.Building.ValuationBuildingQuotientComparison

/-! # KP Proposition 13.7.4 (1) on the reduced building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

open ParahoricBuildingData.LieFiltrationData

/-- KP Proposition 13.7.4 (1) for the reduced building of supplied parahoric data with common
apartments and a periodic, adjoint-compatible Lie filtration. A strict-depth coset with
representative in `𝔤_{x,r}` is degenerate if it meets `𝔤_{y,s}` for some `s > r`. -/
def DegenerateCosetOfDeeperIntersectionOnBuildingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G), P.toValuationBuildingData.HasCommonApartments →
    ∀ (L : P.LieFiltrationData) (hL : L.IsAdjointCompatible), L.IsPeriodic →
    ∀ (x y : P.ReducedBuilding) (r s : ℝ), r < s →
    ∀ X ∈ lieFiltrationOnBuilding hL x r,
      (∃ Y ∈ lieFiltrationOnBuilding hL y s, Y - X ∈ lieFiltrationPlusOnBuilding hL x r) →
        IsDegenerateLieCoset (lieFiltrationPlusOnBuilding hL x r) X

end Langlands.Geometry.Building
