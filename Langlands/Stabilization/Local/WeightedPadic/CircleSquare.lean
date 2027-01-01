import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Polynomial.Div

/-! # Square factors from a continuous phase on the unit circle -/

open Polynomial

namespace Langlands.Stabilization.Local.WeightedPadic

/-- If the phase of a polynomial extends continuously and without zeros over
its unit roots, the polynomial is a square times a factor with no unit roots. -/
def CircleSquareStatement : Prop :=
  ∀ (q : ℂ[X]) (k : Circle → ℂ), q ≠ 0 → Continuous k → (∀ z, k z ≠ 0) →
    (∀ z : Circle, q.eval (z : ℂ) = k z * (‖q.eval (z : ℂ)‖ : ℂ)) →
    ∃ d e : ℂ[X], q = d ^ 2 * e ∧ ∀ z : Circle, e.eval (z : ℂ) ≠ 0

#check CircleSquareStatement

end Langlands.Stabilization.Local.WeightedPadic
