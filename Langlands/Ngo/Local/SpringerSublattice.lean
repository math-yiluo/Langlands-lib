import Langlands.Ngo.Local.SpringerSchemeQuotient

/-! # Geometric Springer quotients for finite-index sublattices -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2200000 in
/-- Restricting the lift of the free component quotient to a finite-index
subgroup preserves bounded orbit representatives and proper representability. -/
def SpringerSublatticeStatement : Prop :=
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
    let T := (algSpec (CommRingCat.of K)).obj (op A)
    ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor),
      P.FiniteType → M.Projective →
      ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
        (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
        ∀ (H : Subgroup Λ) [H.FiniteIndex],
          c.HasSpringerTruncation a (l.comp H.subtype) M ∧
          ∀ R : M.Reduction,
            ∃ (B : c.ReducedLatticeAction a (l.comp H.subtype) R)
              (Y : Over S) (ρ : R.X ⟶ Y),
              IsReduced Y.left ∧ IsProper Y.hom ∧
              Langlands.AlgebraicGeometry.PointTopology.HasFiniteAffineNeighborhoods Y.left ∧
              IsFppfActionQuotient B.action ((schemeSheaf S).map ρ) ∧
              Etale ρ.left ∧ Surjective ρ.left ∧
              ∀ x y : T ⟶ R.X, x ≫ ρ = y ≫ ρ ↔ ∃ i : H,
                ((c.action a).action A).smul (l i.val) (R.points A x) = R.points A y

end Langlands.Ngo.Local
