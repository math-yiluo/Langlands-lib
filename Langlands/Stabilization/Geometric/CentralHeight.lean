import Langlands.Stabilization.Geometric.HeightDomain

/-! Central translations on the height domains. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

open AdelicGroupPoints

/-- The height of a central tuple before applying the map on character duals. -/
def GlobalCentralTorus.torusHeight {F : Type u} [Field F] [NumberField F]
    {G : GlobalKGroup F} (Z : GlobalCentralTorus G) (V : Finset (Place F)) (z : Z.Points V) :
    RealCharacterDual F Z.Z.toGrp :=
  letI : IsAffine Z.Z.toGrp.X.left := Z.induced.isAffine
  ∑ v : V, characterLog F Z.Z.toGrp (ofPlace F Z.Z.toGrp v.val (Z.toPlacePoints v.val (z v)))

/-- Compatibility of the central embedding with localization and heights,
and its factorization through both height domains. -/
def CentralHeightStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    (Z : GlobalCentralTorus G),
    (∀ (i : G.Index) (v : Place F) (z : Z.LocalPoints v),
      ((G.localization v).component i).toPlacePoints
        (rationalPoints.map ((Z.localTorus v).embed ((G.localization v).index i)) z) =
      affinePointsTarget Z.Z.toGrp (Z.embed i) (placeCompletion F v) (Z.toPlacePoints v z)) ∧
    (∀ (V : Finset (Place F)) (i : G.Index) (z : Z.Points V),
      (G.height V i (Z.embedAt V (G.indices V i) z)).toAdd =
        realCharacterDualMap F Z.Z.toGrp (G.component i).G (Z.embed i) (Z.torusHeight V z)) ∧
    (∀ i z, Z.embedAdeles i z ∈ Z.adelicDomain i) ∧
    ∀ V j z, Z.embedAt V j z ∈ Z.domain V j

end Langlands.Stabilization.Geometric
