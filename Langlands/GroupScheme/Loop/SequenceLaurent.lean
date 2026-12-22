import Langlands.AlgebraicGeometry.IndSchemePresentation.StageBound
import Langlands.GroupScheme.Loop.Framed
import Langlands.GroupScheme.Torus.BoundedSequences

/-! # Bounded sequences as points on the punctured disc -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.IndSchemePresentation Langlands.GroupScheme.CharacterAction

namespace Langlands.GroupScheme.Loop

/-- Evaluate every Laurent coefficient at each coordinate of a product of fields. -/
noncomputable def laurentEvaluation (K : Type u) [Field K] :
    LaurentSeries (ℕ → K) →+* (ℕ → LaurentSeries K) :=
  RingHom.pi (f := fun _ : ℕ => LaurentSeries K) fun i =>
    laurentMap (k := CommRingCat.of K) (sequenceEval K i)

/-- Families over the product punctured disc are exactly sequences of
points on which each regular function has bounded pole order. -/
def SequenceLaurentStatement : Prop :=
  ∀ (K : Type u) [Field K],
    let O := (Valued.v (R := LaurentSeries K)).valuationSubring
    let A := CommAlgCat.of K K
    let R := CommAlgCat.of K (ℕ → K)
    Function.Injective (laurentEvaluation K) ∧
    (laurentEvaluation K).range = boundedSequences O ∧
    ∀ (V : Over (Spec (CommRingCat.of (PowerSeries K)))) [IsAffine V.left]
      (x : ℕ → (puncturedSpec (k := CommRingCat.of K) A ⟶ V)),
      (∃! p : puncturedSpec (k := CommRingCat.of K) R ⟶ V,
        ∀ i, puncturedSpecMap (sequenceEval K i) ≫ p = x i) ↔
      ∀ z : Γ(V.left, ⊤),
        (fun i => (Spec.preimage ((x i).left ≫ V.left.isoSpec.hom)).hom z) ∈ boundedSequences O

end Langlands.GroupScheme.Loop
