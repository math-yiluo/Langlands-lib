import Langlands.Ngo.Local.SpringerLattice
import Langlands.GroupScheme.Loop.SpringerCriterion
import Langlands.GroupScheme.Torus.BoundedSequences

/-! # A loop criterion for truncation modulo the component lattice -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.GroupScheme.Loop

/-- Every regular function on the disc group has bounded pole orders
along this sequence of loops. -/
def BoundedLoopSequence {K : Type u} [Field K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    (g : ℕ → (loop (k := CommRingCat.of K) G).obj (CommAlgCat.of K K)) : Prop :=
  let x : ℕ → (puncturedSpec (k := CommRingCat.of K) (CommAlgCat.of K K) ⟶ G.X) := g
  ∀ z : Γ(G.X.left, ⊤),
    (fun i => (Spec.preimage ((x i).left ≫ G.X.left.toSpecΓ)).hom z) ∈
      CharacterAction.boundedSequences (Valued.v (R := LaurentSeries K)).valuationSubring

/-- After passing to a subsequence, left translation by centralizer loops
makes all the representatives simultaneously bounded. -/
def SpringerDatum.CentralizerFamily.HasBoundedTranslates {K : Type u} [Field K]
    {G J : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
    {D : SpringerDatum (k := CommRingCat.of K) G}
    {C : Over (Spec (CommRingCat.of (PowerSeries K)))} {χ : D.V ⟶ C}
    (s : D.CentralizerFamily J χ) : Prop :=
  let A := CommAlgCat.of K K
  ∀ g : ℕ → (loop (k := CommRingCat.of K) G).obj A, (∀ i, D.IntegralOrbit (g i)) →
    ∃ (φ : ℕ → ℕ) (j : ℕ → (loop (k := CommRingCat.of K) J).obj A),
      StrictMono φ ∧ BoundedLoopSequence (K := K) G (fun i => s.referenceLoop A (j i) * g (φ i))

end Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

/-- The geometric truncation problem is equivalent to bounding loop representatives
by centralizer translations along subsequences. -/
def SpringerTruncationCriterionStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
      (M : IndSchemePresentation (affineSpringer p b ε a).toFunctor), M.FiniteType →
    ∀ (Λ : Type u) [CommGroup Λ] (l : Λ →* (c.picard a).obj (CommAlgCat.of K K)),
      c.IsComponentLift a l P →
      (c.HasSpringerTruncation a l M ↔ (c.family a).HasBoundedTranslates (K := K))

end Langlands.Ngo.Local
