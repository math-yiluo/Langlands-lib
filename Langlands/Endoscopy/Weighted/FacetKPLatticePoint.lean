import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Geometry.Building.KPLieLatticePointSeparation
import Langlands.Geometry.Building.ValuationBuildingQuotientComparison

/-! # Moy–Prasad lattices determine a point of the reduced building

This module proves `KPLatticePointStatement`: for a datum of a valid Bruhat–Tits
assignment, two points of the reduced building with the same Moy–Prasad Lie
lattices at all rational depths are equal.

By the building axiom, two points `y, y'` of the reduced building lie in one
translated apartment: `y = g • x` and `y' = g • x'` with `x, x'` in the
apartment. The lattices at these points are `Ad(g) 𝔤_{x,d}` and
`Ad(g) 𝔤_{x',d}`, and `Ad(g)` is injective, so `𝔤_{x,d} = 𝔤_{x',d}` for every
rational `d`. Then `x = x'` by
`ParahoricBuildingData.eq_of_lieFiltrationReal_eq`, which uses only the positive
rational depths. The unramified-descent hypothesis of the statement is not used.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

universe u
set_option backward.isDefEq.respectTransparency false

/-- `Ad(g)` is injective on the integral Lie algebra. -/
private theorem adjoint_injective {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] (g : rationalPoints G) :
    Function.Injective (GenericLie.adjoint 𝒪[F] g) := fun X Y hXY => by
  have := congrArg (GenericLie.adjoint 𝒪[F] g⁻¹) hXY
  rwa [← GenericLie.adjoint_mul, ← GenericLie.adjoint_mul, inv_mul_cancel,
    GenericLie.adjoint_one, GenericLie.adjoint_one] at this

/-- **Lattices determine the point.** Two points of the reduced building of a
datum of a valid assignment with the same Moy–Prasad lattices at all rational
depths are equal. -/
theorem kpLatticePoint : KPLatticePointStatement.{u} := by
  intro 𝔅 h𝔅 _ F _ _ _ _ G _ hG hP hL y y' h
  have hcommon : (𝔅.datum F G hG).base.toValuationBuildingData.HasCommonApartments :=
    (h𝔅 F G hG).existenceOfBuilding.building.hasCommonApartments _
  obtain ⟨g, x, x', hx, hx'⟩ := hcommon y y'
  have hx : g • (𝔅.datum F G hG).base.apartmentMap x = y := hx
  have hx' : g • (𝔅.datum F G hG).base.apartmentMap x' = y' := hx'
  subst hx hx'
  suffices hxx : x = x' by rw [hxx]
  refine ParahoricBuildingData.eq_of_lieFiltrationReal_eq
    Langlands.Geometry.Building.centralizerModel
    Langlands.Geometry.Building.affineRootGroupModel
    Langlands.Geometry.Building.minimalCongruentOrder hP fun q _ => ?_
  have hq := h q
  rw [ParahoricBuildingData.LieFiltrationData.lieFiltrationOnBuilding_smul_apartmentMap,
    ParahoricBuildingData.LieFiltrationData.lieFiltrationOnBuilding_smul_apartmentMap] at hq
  exact Submodule.map_injective_of_injective (adjoint_injective g) hq

end Langlands.Endoscopy.Weighted.Facet
