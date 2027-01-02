import Langlands.Stabilization.Local.WeightedReal.RealRootStrip
import Mathlib.Analysis.Complex.Liouville

/-! # Derivative estimates for a pole-corrected inverse real gamma factor -/

noncomputable section

open Complex
open scoped ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Reciprocal of the real gamma factor after cancellation of its possible
simple pole at zero. The shifted expression also defines its value at zero. -/
def inverseRealGamma (N : ℕ) (z : ℂ) : ℂ :=
  (if N = 0 then (1 : ℂ) else z + N) / 2 * realGammaFactor (N + 1) z

/-- Uniform in the imaginary shift, the derivatives along imaginary lines
have at most linear growth in the argument and cost one slope factor per order. -/
def InverseGammaStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, N ≤ 1 →
    (∀ z : ℂ, -(1 / 2) ≤ z.re → AnalyticAt ℂ (inverseRealGamma N) z ∧
      ‖inverseRealGamma N z‖ ≤ C * (1 + ‖z‖) ∧
      (z ≠ 0 ∨ N ≠ 0 → inverseRealGamma N z =
        ((if N = 0 then z else 1) * realGammaFactor N z)⁻¹)) ∧
    ∀ a b : ℝ, let f := fun t : ℝ => inverseRealGamma N ((a + b * t : ℝ) * I)
    ContDiff ℝ ∞ f ∧ ∀ (j : ℕ) (t : ℝ),
      ‖iteratedDeriv j f t‖ ≤ (j.factorial : ℝ) * (C * (2 + |a + b * t|)) *
        (2 * (1 + |b|)) ^ j

end Langlands.Stabilization.Local.WeightedReal
