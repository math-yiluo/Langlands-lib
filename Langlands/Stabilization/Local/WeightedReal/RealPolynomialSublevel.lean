import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Real polynomial sublevel volumes for logarithmic weights -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Continuous maps whose scalar components have degree at most `d` on every affine line. -/
def PolynomialOnLines {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (d : ℕ) (p : E → F) : Prop :=
  Continuous p ∧ ∀ (x y : E) (φ : StrongDual ℝ F), ∃ q : Polynomial ℝ,
    q.natDegree ≤ d ∧ ∀ t : ℝ, q.eval t = φ (p (x + t • y))

/-- A discrete power bound with normalization at any point of a fixed compact set. -/
def RealPolynomialSublevelStatement (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] : Prop :=
  ∀ (K S : Set E), IsCompact K → IsCompact S → ∀ d : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : E → F, PolynomialOnLines d p → ∀ x ∈ S, ∀ N : ℕ, 0 < N →
      (N : ℝ) * μ.real {z ∈ K | ((d : ℝ) + 1) * (2 * N : ℝ) ^ d * ‖p z‖ < ‖p x‖} ≤ C

#check PolynomialOnLines
#check RealPolynomialSublevelStatement

end Langlands.Stabilization.Local.WeightedReal
