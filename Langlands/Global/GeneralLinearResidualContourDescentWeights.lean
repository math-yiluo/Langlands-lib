import Langlands.Global.GeneralLinearResidualIntervalContourIndex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! # The multiplicities and scalar weights in the descending contour step -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

/-- The weight for a contour with `r` intervals and `t` distinguished
singletons, with regularized reversal constant `c`. The exponent `r - 1` is the
dimension of the contour: the `r` interval centres satisfy one central equation. -/
def intervalContourWeight (r t : ℕ) (c : ℂ) : ℂ :=
  c / ((2 * Real.pi : ℂ) ^ (r - 1) * ((r - t).factorial : ℂ))

/-- Averaging over the possible new positions for the singleton changes
the factorial to the one at the next descending step. -/
theorem intervalContourWeight_stationary (r t : ℕ) (c : ℂ) (ht : 0 < t) (htr : t ≤ r) :
    intervalContourWeight r t c / ((r - t + 1 : ℕ) : ℂ) = intervalContourWeight r (t - 1) c := by
  have hr : r - (t - 1) = r - t + 1 := by omega
  simp only [intervalContourWeight, hr, Nat.factorial_succ, Nat.cast_mul, div_div]
  congr 1
  ring

/-- In the residue branch one interval disappears, and the contour dimension
drops by one. The factor `2π` from the contour integral and the ratio of
reversal constants give exactly the weight of the joined partition. The moved
singleton joins a later interval, so `t < r`. -/
theorem intervalContourWeight_residue (r t : ℕ) (c c' : ℂ) (ht : 0 < t) (htr : t < r)
    (hc : c ≠ 0) :
    (2 * Real.pi : ℂ) * intervalContourWeight r t c * (c' / c) =
      intervalContourWeight (r - 1) (t - 1) c' := by
  let a : ℂ := 2 * Real.pi
  have ha : a ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hf : ((r - t).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero (r - t))
  have hr : r - 1 = (r - 1 - 1) + 1 := by omega
  have hidx : r - 1 - (t - 1) = r - t := by omega
  unfold intervalContourWeight
  rw [hidx]
  change a * (c / (a ^ (r - 1) * ((r - t).factorial : ℂ))) * (c' / c) =
    c' / (a ^ (r - 1 - 1) * ((r - t).factorial : ℂ))
  rw [show a ^ (r - 1) = a ^ (r - 1 - 1) * a from
    (congrArg (a ^ ·) hr).trans (pow_succ a (r - 1 - 1))]
  field_simp [ha, hc, hf]

/-- Reindex the sum of singleton contour contributions by the resulting
marked intervals, at a fixed multiset of inducing representations. -/
theorem tsum_singletonContourMove_reindex {C : Type*} (w : Multiset C)
    (I : {p : MarkedIntervalList C // intervalLabelMultiset p.intervals = w} → ℂ) :
    (∑' move : {p : SingletonContourMove C // intervalLabelMultiset p.source = w},
      I (singletonContourMoveEquivForLabels w move)) = ∑' p, I p :=
  (singletonContourMoveEquivForLabels w).tsum_eq I

end Langlands.Global.GeneralLinearResidual
