import Langlands.Ngo.Local.SpringerLattice

/-! # Projectivity of the reduced Springer fibre for a trivial component lattice -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2400000 in
/-- The reduced affine Springer fibre is quasi-compact exactly when the
component lattice is trivial. In this case the fibre and the quotient
by the lattice are projective. -/
def SpringerCompactStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor),
      P.FiniteType → M.Projective → ∀ R : M.Reduction,
      letI := P.geometricTopology
      (QuasiCompact R.X.hom ↔ IsProjectiveMorphism R.X.hom) ∧
      (QuasiCompact R.X.hom ↔ ∃ n, M.stageRange n = Set.univ) ∧
      (QuasiCompact R.X.hom ↔
        ∀ j : (c.picard a).obj A, ∃ n : ℕ, 0 < n ∧ j ^ n ∈ connectedComponent 1) ∧
      ∀ (Λ : Type u) [CommGroup Λ] [Group.FG Λ] [IsMulTorsionFree Λ]
        (l : Λ →* (c.picard a).obj A), c.IsComponentLift a l P →
        (QuasiCompact R.X.hom ↔ Subsingleton Λ) ∧
        (Subsingleton Λ → c.HasProjectiveLatticeQuotient a l R)

end Langlands.Ngo.Local
