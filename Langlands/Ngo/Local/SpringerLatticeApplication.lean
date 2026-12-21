import Langlands.Ngo.Local.SpringerLattice

/-! # Geometry of the lattice action on an affine Springer fibre -/

universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1800000 in
/-- Freeness and the geometry of the projective quotient on the split
geometric disc. Truncation and projective representability are explicit
inputs at the steps where they are used. -/
def SpringerLatticeApplicationStatement : Prop :=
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
    let T₀ := (algSpec (CommRingCat.of K)).obj (op A)
    let F := (affineSpringer p b ε a).toFunctor
    let H := c.picard a ⋙ forget CommGrpCat
    (∃ P : IndSchemePresentation H, P.FiniteType) ∧
    (∃ M : IndSchemePresentation F, M.Projective ∧ M.FiniteType) ∧
    ∀ (P : IndSchemePresentation H) (M : IndSchemePresentation F), P.FiniteType →
      M.FiniteType → ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
      (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
      let t := fun i => ((c.action a).action A).smul (l i)
      (∀ i x, t i x = x → i = 1) ∧
      (∀ d n, {i | ∃ x ∈ M.stageRange d, t i x ∈ M.stageRange n}.Finite) ∧
      (c.HasSpringerTruncation a l M → M.HasBoundedNeighborhoods ∧ Nonempty M.Reduction) ∧
      ∀ R : M.Reduction,
        Function.Bijective (R.points A) ∧
        (∀ (B : c.ReducedLatticeAction a l R) (T : Over S) (x : T ⟶ R.X),
          Function.Injective (fun d : T ⟶ B.D.X => B.action.act d x)) ∧
        (c.HasProjectiveLatticeQuotient a l R →
          ∃ (B : c.ReducedLatticeAction a l R) (Y : Over S) (π : R.X ⟶ Y),
            IsProjectiveMorphism Y.hom ∧ LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧
            IsSeparated Y.hom ∧ IsFppfActionQuotient B.action ((schemeSheaf S).map π) ∧
            Etale π.left ∧ Surjective π.left ∧
            (∀ (T : Over S) (x y : T ⟶ R.X),
              x ≫ π = y ≫ π ↔ ∃! d : T ⟶ B.D.X, B.action.act d x = y) ∧
            ∃ q : F.obj A → (T₀ ⟶ Y), Function.Surjective q ∧
              (∀ x : T₀ ⟶ R.X, q (R.points A x) = x ≫ π) ∧
              ∀ x y, q x = q y ↔ ∃! i, t i x = y)

end Langlands.Ngo.Local
