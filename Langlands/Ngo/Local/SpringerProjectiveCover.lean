import Langlands.Ngo.Local.SpringerQuotientSpace
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeLocalGeometry

/-! # A finite surjection from a projective truncation to the Springer quotient -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- One reduced projective stage maps finitely and surjectively onto the
fppf quotient of the reduced Springer fibre by lattice translations. -/
def SpringerProjectiveCoverStatement : Prop :=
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
      M.Projective → ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
      (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
      ∀ (R : M.Reduction) (B : c.ReducedLatticeAction a l R),
        let Q := B.action.quotientSheaf
        let π : (schemeYoneda S).obj R.X ⟶ Q.obj := B.action.quotientMap.hom
        ∃ (n : ℕ) (Z : Over S) (i : Z ⟶ M.X n) (j : Z ⟶ R.X),
          IsReduced Z.left ∧ IsProjectiveMorphism Z.hom ∧ IsClosedImmersion i.left ∧
          Surjective i.left ∧ IsClosedImmersion j.left ∧
          (∀ (D : CommAlgCat.{u} K) (x : (algSpec (CommRingCat.of K)).obj (op D) ⟶ Z),
            R.points D (x ≫ j) = M.points n D (x ≫ i)) ∧
          Langlands.AlgebraicGeometry.AlgebraicSpace.IsFinite ((schemeYoneda S).map j ≫ π) ∧
          IsSurjective ((schemeYoneda S).map j ≫ π)

end Langlands.Ngo.Local
