import Langlands.Geometry.Building.KPUnramifiedComparisonZeroFieldProof
import Langlands.Geometry.Building.KPUnramifiedComparisonRootHelpers
import Langlands.Geometry.Building.UnramifiedQuotientLift
import Langlands.Geometry.Building.UnramifiedStabilizerDescent
import Langlands.Geometry.Building.UnramifiedZeroDescentProof
import Langlands.Geometry.Building.RootGroupActionAxiomProof
import Langlands.Geometry.Building.ParahoricNonnegativeRootGenerators
import Langlands.Geometry.Building.ValuationBuildingApartmentAxiomsProof
import Langlands.Geometry.Building.ChapterSevenBuildingAxiomsProof
import Langlands.Geometry.Building.KPLocalMoyPrasadDepthZeroProof

/-!
# Descent of the depth-zero groups along a special-torus apartment lift

For a special-torus apartment lift `L` of building data `P` of `G` over `F`, write
`ι : G(F) → G(K)`, `K = F^ur`. This module proves `ι⁻¹(G(K)_{e x,0}) = P_x` for every point `x`
of the apartment, the depth-zero case of KP Proposition 9.8.3(2). The building of `G` over `F`
embeds `G(F)`-equivariantly in the building over `K`, so `ι⁻¹` of the fixer of `[e x]` is the
fixer of `[x]`; KP Proposition 9.3.24 descends `G(K)^0` to `G(F)^0`; and KP Axiom 4.1.8(2) with
KP Lemma 7.4.4(3) identifies `G(F)^0 ∩ G(F)_x` with `P_x`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

private instance liftParahoricDescentAffineHom {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom
    (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
    (L : t.ApartmentLift)

/-- The depth-zero root subgroups at `y` fix the lifted point `[e y]` of the building over
`K`, hence so does the generated group `G(F)^♯_y`. -/
theorem sharpFixer_le_comap_fixer (y : P.Apartment) :
    P.sharpFixer {y} ≤ (L.buildingData.fixer (L.buildingData.apartmentMap (L.e y))).comap
      (rationalExtend F (UnramifiedClosure F) G) := by
  apply MaximalUnramified.sharpFixer_le_comap_of_rootFiltration
    P.toValuationBuildingData L.buildingData L.e y
  intro a g hg
  have h1 := L.filtration_mem_rootFiber y a 0 g (by simpa using hg)
  have h2 := L.buildingData.rootFiltrationSpan_le_sharpFixer (L.e y) (L.rootFiber a)
    (fun b hb => hb.1) (by simpa using h1)
  exact L.buildingData.sharpFixer_le_fixer (L.e y) h2

/-- The `G(F)`-equivariant map from the building of `G` over `F` to the building over `K`
determined by the lift: `g · [y] ↦ ι(g) · [e y]`. -/
def buildingMap : P.ReducedBuilding → L.buildingData.ReducedBuilding :=
  MaximalUnramified.quotientLift P.toValuationBuildingData L.buildingData L.e L.normalizer
    L.sharpFixer_le_comap_fixer

theorem buildingMap_apartmentMap (y : P.Apartment) :
    L.buildingMap (P.apartmentMap y) = L.buildingData.apartmentMap (L.e y) :=
  MaximalUnramified.quotientLift_apartment P.toValuationBuildingData L.buildingData L.e
    L.normalizer L.sharpFixer_le_comap_fixer y

theorem buildingMap_smul (g : rationalPoints G) (z : P.ReducedBuilding) :
    L.buildingMap (g • z) = rationalExtend F (UnramifiedClosure F) G g • L.buildingMap z :=
  MaximalUnramified.quotientLift_smul P.toValuationBuildingData L.buildingData L.e
    L.normalizer L.sharpFixer_le_comap_fixer g z

/-- The building map is injective (KP §9.2, via common apartments over `F`). -/
theorem buildingMap_injective : Function.Injective L.buildingMap := by
  obtain ⟨R, hR⟩ := UnramifiedBuildingDescent.exists_satisfiesBuildingAxiom
    valuationBuildingApartmentAxioms chapterSevenBuildingAxioms P.toValuationBuildingData
  exact MaximalUnramified.quotientLift_injective P.toValuationBuildingData L.buildingData L.e
    L.normalizer L.sharpFixer_le_comap_fixer hR L.e_injective
    (maximalUnramifiedApartmentInjective F _ L.buildingData)

/-- `ι⁻¹(G(K)_{[e y]}) = G(F)_{[y]}`: the fixers of a lifted point descend. -/
theorem comap_fixer (y : P.Apartment) :
    (L.buildingData.fixer (L.buildingData.apartmentMap (L.e y))).comap
        (rationalExtend F (UnramifiedClosure F) G) =
      P.fixer (P.apartmentMap y) := by
  rw [← L.buildingMap_apartmentMap y]
  exact MaximalUnramified.fixer_comap P.toValuationBuildingData L.buildingData L.buildingMap
    L.buildingMap_injective L.buildingMap_smul (P.apartmentMap y)

/-- **Depth-zero descent along a lift.** `ι⁻¹(G(K)_{e y,0}) = P_y` for the norm-defined
depth-zero group `G(K)_{e y,0}` (KP Proposition 9.8.3(2) at depth zero). -/
theorem comap_moyPrasad_zero (hP : P.SatisfiesApartmentAxioms) (y : P.Apartment) :
    (L.buildingData.moyPrasad L.centralizer_isTorus (L.e y) 0).comap
        (rationalExtend F (UnramifiedClosure F) G) =
      P.parahoricAt y := by
  let E := UnramifiedZeroDatum.ofConnectedReductive
    (baseChanged F (UnramifiedClosure F) G) L.buildingData.isConnectedReductive
  rw [← E.zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison
    L.buildingData unramifiedZeroFixerSharpComparison L.centralizer_isTorus (L.e y),
    Subgroup.comap_inf, L.comap_fixer y,
    ((unramifiedZeroDescent F G P.isConnectedReductive).2 E).2 P.i P.centralizer.j P.zeroDatum]
  change _ = P.parahoric {y}
  rw [P.parahoric_eq_nonnegativeRootSubgroup hP {y}]
  have hb : P.IsBoundedSubset {y} := fun f => by
    rw [Set.image_singleton]
    exact bddAbove_singleton
  rw [← (rootGroupActionAxiom F G P hP).1 {y} (Set.singleton_nonempty y) hb,
    ParahoricBuildingData.zeroFixer, Set.image_singleton]
  exact congrArg (P.zeroSubgroup ⊓ ·) (P.apartment.pointwiseFixer_singleton _).symm

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

end Langlands.Geometry.Building
