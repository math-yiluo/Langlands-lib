import Langlands.Ngo.Local.SpringerQuotientSpace
import Langlands.AlgebraicGeometry.AlgebraicSpace.StructuralCompactness
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceWeilRestriction

/-! # A quasi-compact atlas for the quotient of the reduced Springer fibre -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- The canonical quotient is of finite type over the geometric field.
Some quasi-compact open in the reduction still gives an étale atlas. -/
def SpringerQuotientFiniteTypeStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    let S := Spec (CommRingCat.of K)
    let F := (affineSpringer p b ε a).toFunctor
    let H := c.picard a ⋙ forget CommGrpCat
    ∀ (P : IndSchemePresentation H) (M : IndSchemePresentation F), P.FiniteType →
      M.FiniteType → ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
      (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
      ∀ (R : M.Reduction) (B : c.ReducedLatticeAction a l R),
        let Q := B.action.quotientSheaf
        let π : (schemeYoneda S).obj R.X ⟶ Q.obj := B.action.quotientMap.hom
        (∃ h : IsAlgebraicSpace S Q, FiniteTypeOverBase ⟨Q, h⟩ ∧
          FinitePresentationOverRing K ⟨Q, h⟩) ∧
        ∃ (V : Over S) (j : V ⟶ R.X), IsOpenImmersion j.left ∧ CompactSpace V.left ∧
          IsEtale ((schemeYoneda S).map j ≫ π) ∧ IsSurjective ((schemeYoneda S).map j ≫ π)

end Langlands.Ngo.Local
