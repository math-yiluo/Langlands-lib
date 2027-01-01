import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential

/-! # A disk estimate for rational families on a unitary line -/

noncomputable section

open Metric

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u

/-- The axis values have a common denominator with the indicated nonreal roots,
counted with multiplicity, and numerator degree at most the denominator degree. -/
def HasAxisDenominator {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : ℝ → V) {n : ℕ} (p : Fin n → ℂ) : Prop :=
  (∀ i, (p i).im ≠ 0) ∧ ∃ a : Fin (n + 1) → V, ∀ t : ℝ,
    (∏ i, ((t : ℂ) - p i)) • f t = ∑ j, (t : ℂ) ^ (j : Fin (n + 1)).val • a j

/-- A rational family bounded by one on the real axis admits a uniform bound on
any centered disk whose radius times the sum of reciprocal pole distances is at most a half. -/
def RationalCircleStatement : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V] (f : ℝ → V)
    {n : ℕ} (p : Fin n → ℂ), HasAxisDenominator f p → (∀ t, ‖f t‖ ≤ 1) →
    ∀ r : ℝ, 0 < r → 2 * r * (∑ i, ‖p i‖⁻¹) ≤ 1 →
      ∃ g : ℂ → V, AnalyticOnNhd ℂ g (closedBall 0 r) ∧ (∀ t : ℝ, g t = f t) ∧
        ∀ z ∈ closedBall (0 : ℂ) r, ‖g z‖ ≤ Real.exp 2

end Langlands.Stabilization.Local.WeightedReal
