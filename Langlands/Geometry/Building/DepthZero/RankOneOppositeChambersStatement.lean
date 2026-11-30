import Langlands.Geometry.Building.DepthZero.Definitions
import Langlands.Geometry.Building.BuildingFacetClosure

/-!
# Two chambers at a vertex in relative rank one: positive subgroups

`RankOneOppositeChambersPositiveStatement` asserts that for a KP building datum of relative rank
one satisfying the group axioms, the positive subgroups `P_{C,0+}` and `P_{C',0+}` of two distinct
chambers incident to a vertex `y` meet inside the positive subgroup `P_{x,0+}` of the facet `x`
of `y`. In the finite reductive quotient `Ḡ_x(𝓀)` this says that the unipotent radicals of the
two Borel subgroups attached to `C` and `C'` meet trivially (KP Axiom 4.1.22(2),(5),(7)).

This file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-- **Positive subgroups of two chambers at a vertex, relative rank one.** For every KP building
datum `D` of a group `G` over a nonarchimedean local field `F` with `D.SatisfiesGroupAxioms` and
`Module.finrank ℤ (characterLattice D.base.S) = 1`, every vertex `y` of the reduced building
with building facet `x ∋ y`, and every two distinct chambers `C ≠ C'` whose closures
`buildingFacetClosure` contain `y`, the intersection of the positive subgroups
`(D.quotients.quotient C).positivePoints ⊓ (D.quotients.quotient C').positivePoints` lies in
`(D.quotients.quotient x).positivePoints`. All three are subgroups of `G(F)`. -/
def RankOneOppositeChambersPositiveStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (D : KPBuildingDatum G),
    D.SatisfiesGroupAxioms →
      Module.finrank ℤ (characterLattice D.base.S) = 1 →
      ∀ (x C C' : BuildingFacet D.base.toValuationBuildingData) (y : D.base.ReducedBuilding),
        D.base.IsVertex y → y ∈ x.val →
        D.base.IsChamber C.val → D.base.IsChamber C'.val → C ≠ C' →
        y ∈ D.base.buildingFacetClosure C → y ∈ D.base.buildingFacetClosure C' →
          (D.quotients.quotient C).positivePoints ⊓ (D.quotients.quotient C').positivePoints ≤
            (D.quotients.quotient x).positivePoints

end Langlands.Geometry.Building
