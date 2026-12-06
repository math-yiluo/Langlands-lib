import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Haar scaling for triangular affine coordinates
-/

open MeasureTheory
open scoped BigOperators NNReal

namespace Langlands.HarmonicAnalysis

universe u v

/-- In finitely many additive coordinates, a continuous map with invertible diagonal
blocks and corrections depending on strictly lower coordinates is a homeomorphism.
Its Haar pushforward scale is the product of those of the blocks. -/
def TriangularAffineHaarStatement : Prop :=
  ∀ (I : Type u) [Fintype I] (X : I → Type v)
    [∀ i, AddCommGroup (X i)] [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicalAddGroup (X i)]
    [∀ i, SecondCountableTopology (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    (rank : I → ℕ) (D : ∀ i, X i ≃ₜ+ X i) (f : (∀ i, X i) → ∀ i, X i), Continuous f →
    (∀ i x y, (∀ j, rank j < rank i → x j = y j) →
      f x i - D i (x i) = f y i - D i (y i)) →
    ∀ (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsAddLeftInvariant]
      (c : I → ℝ≥0), (∀ i, Measure.map (D i) (μ i) = c i • μ i) →
      ∃ e : (∀ i, X i) ≃ₜ (∀ i, X i), (e : (∀ i, X i) → ∀ i, X i) = f ∧
        Measure.map e (Measure.pi μ) = (∏ i, c i) • Measure.pi μ

end Langlands.HarmonicAnalysis
