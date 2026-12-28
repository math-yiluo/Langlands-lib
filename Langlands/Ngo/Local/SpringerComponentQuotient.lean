import Langlands.Ngo.Local.SpringerSchemeQuotient

/-! # Projectivity of the Springer quotient for lattices separating components -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2000000 in
/-- If nonidentity lattice translations move every rational point into a different
connected component, the reduced Springer quotient is projective and the
quotient map admits an open and closed section. -/
def SpringerComponentQuotientStatement : Prop :=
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
        let T := (algSpec (CommRingCat.of K)).obj (op A)
        let x₀ := IsLocalRing.closedPoint K
        (∀ (x : T ⟶ R.X) (i : Λ),
          (B.action.act (B.points i) x).left x₀ ∈ connectedComponent (x.left x₀) → i = 1) →
        ∃ (Y : Over S) (π : R.X ⟶ Y) (j : Y ⟶ R.X),
          IsReduced Y.left ∧ IsProjectiveMorphism Y.hom ∧
          IsFppfActionQuotient B.action ((schemeSheaf S).map π) ∧
          Etale π.left ∧ Surjective π.left ∧ j ≫ π = 𝟙 Y ∧
          IsClosedImmersion j.left ∧ IsOpenImmersion j.left

end Langlands.Ngo.Local
