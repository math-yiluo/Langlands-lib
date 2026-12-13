import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u

open MeasureTheory
open scoped ContDiff

/-- Cancellation of the generating series for partitions in a positive cone
against smooth compactly supported tests, after a linear substitution. -/
def PositivePartitionCancellationStatement (E : Type u) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ (dx : Measure E), dx.IsAddHaarMeasure →
  ∀ (S : Finset (E →ₗ[ℝ] ℂ)) (T : E →ₗ[ℝ] E),
    (∀ α ∈ S, ∀ X, (α (T X)).re = 0) → (∃ H, ∀ α ∈ S, 0 < (α (T H)).im) →
  ∀ f : E → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    HasSum (fun β : E →ₗ[ℝ] ℂ =>
      (Nat.card {m : Multiset (E →ₗ[ℝ] ℂ) // (∀ α ∈ m, α ∈ S) ∧ m.sum = β} : ℂ) *
        ∫ X, (f X * ∏ α ∈ S, (1 - Complex.exp (α (T X)))) * Complex.exp (β (T X)) ∂dx)
      (∫ X, f X ∂dx)

end Langlands.RealReductive
