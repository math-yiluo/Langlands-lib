import Langlands.Ngo.Local.SpringerSublattice

/-! # Zariski charts on Springer quotients by finite-index sublattices -/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2200000 in
/-- There is a quasi-compact open neighborhood of any given compact set
whose lattice translates cover the reduction and embed into the orbit scheme
after restriction to a sufficiently small finite-index subgroup. -/
def SpringerSublatticeChartsStatement : Prop :=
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
        ∀ (R : M.Reduction) (C : Set R.X.left), IsCompact C →
          ∃ (U : R.X.left.Opens) (t : Λ → (R.X ≅ R.X)) (D : Subgroup Λ),
            C ⊆ U ∧ IsCompact (U : Set R.X.left) ∧ D.FiniteIndex ∧
            (∀ (i : Λ) (x : T ⟶ R.X), R.points A (x ≫ (t i).hom) =
              ((c.action a).action A).smul (l i) (R.points A x)) ∧
            (⋃ i : Λ, Set.range (U.ι ≫ (t i).hom.left)) = Set.univ ∧
            ∀ (H : Subgroup Λ) [H.FiniteIndex], H ≤ D →
              ∃ (B : c.ReducedLatticeAction a (l.comp H.subtype) R)
                (Y : Over S) (π : R.X ⟶ Y),
                IsReduced Y.left ∧ IsProper Y.hom ∧
                IsFppfActionQuotient B.action ((schemeSheaf S).map π) ∧
                Etale π.left ∧ Surjective π.left ∧ IsOpenImmersion (U.ι ≫ π.left) ∧
                ∀ i : Λ, IsOpenImmersion (U.ι ≫ (t i).hom.left ≫ π.left)

end Langlands.Ngo.Local
