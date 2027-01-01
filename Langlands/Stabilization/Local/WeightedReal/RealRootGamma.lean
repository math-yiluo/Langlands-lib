import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # The regularized real root gamma quotient -/

noncomputable section

open Complex

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The gamma factor in the ratio of opposite real normalizing factors,
written using the recurrence at both arguments that vanish at the origin. -/
def realRootGammaRatio (z : ℂ) : ℂ :=
  -(Gamma (1 + z / 2) * Gamma ((1 - z) / 2) /
    (Gamma (1 - z / 2) * Gamma ((1 + z) / 2)))

/-- On a fixed strip the gamma quotient has a bound depending only on the
distance to the imaginary axis. The value at the removable singularity is `-1`. -/
def RealRootGammaStatement : Prop :=
  ∀ z : ℂ, |z.re| ≤ 1 / 4 →
    AnalyticAt ℂ realRootGammaRatio z ∧
    realRootGammaRatio z = (if z = 0 then -1 else
      Gamma (z / 2) * Gamma ((1 - z) / 2) / (Gamma (-z / 2) * Gamma ((1 + z) / 2))) ∧
    (z.re = 0 → ‖realRootGammaRatio z‖ = 1) ∧
    ‖realRootGammaRatio z‖ ≤ Real.exp (8 * |z.re|)

end Langlands.Stabilization.Local.WeightedReal
