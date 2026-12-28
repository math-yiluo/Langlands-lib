import Langlands.Ngo.Local.SpringerComponentQuotient
import Langlands.Ngo.Local.DiscArc

/-! # The reduced lattice quotient in dimension zero -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2400000 in
/-- The reduced Springer fibre in dimension zero is étale and its lattice
quotient is finite étale and projective. This includes unit discriminant. -/
def SpringerZeroQuotientStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p,
    let A := CommAlgCat.of K K
    let S := Spec (CommRingCat.of K)
    let F := (affineSpringer p b ε a).toFunctor
    let H := c.picard a ⋙ forget CommGrpCat
    ∀ (P : IndSchemePresentation H) (M : IndSchemePresentation F), P.FiniteType →
      M.Projective → ((GenericRegular p a ∧ M.dim = 0) ∨
        IsUnit (discArc p a (rootDiscriminant K p.rootDatum))) →
      ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
        (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
        Nonempty M.Reduction ∧ ∀ R : M.Reduction,
          Etale R.X.hom ∧ c.HasProjectiveLatticeQuotient a l R ∧
          ∀ B : c.ReducedLatticeAction a l R,
            ∃ (Y : Over S) (π : R.X ⟶ Y) (j : Y ⟶ R.X),
              IsReduced Y.left ∧ IsProjectiveMorphism Y.hom ∧
              _root_.AlgebraicGeometry.IsFinite Y.hom ∧ Etale Y.hom ∧
              IsFppfActionQuotient B.action ((schemeSheaf S).map π) ∧
              Etale π.left ∧ Surjective π.left ∧ j ≫ π = 𝟙 Y ∧
              IsClosedImmersion j.left ∧ IsOpenImmersion j.left

end Langlands.Ngo.Local
