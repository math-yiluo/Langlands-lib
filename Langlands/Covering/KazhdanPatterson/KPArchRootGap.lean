import Langlands.Covering.KazhdanPatterson.KPArchPowerDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth radial rescaling at zero Cartan distance -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Langlands.KazhdanPatterson.KPArchRadial
open Filter Real Set Polynomial.Chebyshev
open scoped ContDiff _root_.Topology

variable {n : ℕ}

/-- The polynomial derivative formula also holds at zero distance. -/
theorem powerJac_chebyshev (n : ℕ) (t : ℝ) :
    powerJac n t = n * (U ℝ ((n : ℤ) - 1)).eval (cosh t) := by
  by_cases ht : t = 0
  · rw [ht, powerJac_zero, cosh_zero, U_eval_one]
    push_cast
    ring
  have hu := U_real_cosh t ((n : ℤ) - 1)
  push_cast at hu
  rw [sub_add_cancel] at hu
  apply mul_right_cancel₀ (show 2 * sinh t ≠ 0 from mul_ne_zero two_ne_zero (mt sinh_eq_zero.mp ht))
  rw [powerJac_mul]
  linear_combination -2 * (n : ℝ) * hu

private theorem smooth_polynomial (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun x => p.eval x) := by
  simpa only [Polynomial.coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℝ) ∞

/-- Hyperbolic cosine of the divided Cartan parameter, as a function of excess. -/
def rootCosh (n : ℕ) (r : ℝ) : ℝ := cosh (gapInv r / n)

theorem rootCosh_eval (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    (T ℝ n).eval (rootCosh n r) = 1 + r / 2 := by
  rw [rootCosh, T_real_cosh, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    gapInv, cosh_arcosh (by linarith : 1 ≤ 1 + r / 2)]

theorem contDiffOn_rootCosh (hn : 0 < n) : ContDiffOn ℝ ∞ (rootCosh n) (Ici 0) := by
  intro r hr
  let p := T ℝ n
  let a := rootCosh n r
  have hp : ContDiffAt ℝ ∞ (fun x => p.eval x) a := (smooth_polynomial p).contDiffAt
  have hd : p.derivative.eval a = powerJac n (gapInv r / n) := by
    rw [powerJac_chebyshev, show p = T ℝ n from rfl, T_derivative_eq_U, Polynomial.eval_mul,
      Polynomial.eval_intCast, Int.cast_natCast]
    rfl
  have hf := (p.hasDerivAt a).hasFDerivAt_equiv (hd.trans_ne (powerJac_pos hn _).ne')
  have hk : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hp.localInverse hf hk
  have hi : ContDiffAt ℝ ∞ ψ (1 + r / 2) := by
    rw [← rootCosh_eval hn hr]
    exact hp.to_localInverse hf hk
  have he : ∀ᶠ y in 𝓝 a, ψ (p.eval y) = y := (hp.hasStrictFDerivAt' hf hk).eventually_left_inverse
  have hc : ContinuousWithinAt (rootCosh n) (Ici 0) r :=
    continuous_cosh.continuousAt.comp_continuousWithinAt ((continuousOn_gapInv r hr).div_const n)
  have hs : ContDiffAt ℝ ∞ (fun x : ℝ => 1 + x / 2) r := by fun_prop
  refine (hi.comp r hs).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hr
  filter_upwards [hc.eventually he, self_mem_nhdsWithin] with y hy hy₀
  exact hy.symm.trans (congrArg ψ (rootCosh_eval hn hy₀))

theorem contDiffOn_powerJac_root (n : ℕ) {m : ℕ} (hm : 0 < m) :
    ContDiffOn ℝ ∞ (fun r => powerJac n (gapInv r / m)) (Ici 0) := by
  simp_rw [powerJac_chebyshev]
  exact contDiffOn_const.mul ((smooth_polynomial (U ℝ ((n : ℤ) - 1))).comp_contDiffOn
    (contDiffOn_rootCosh hm))

/-- Smooth multiplier taking the square root of the old excess to that of
the new excess, with value `1 / n` at the origin for positive `n`. -/
def rootGapFactor (n : ℕ) (r : ℝ) : ℝ :=
  n / powerJac n (gapInv r / ((2 * n : ℕ) : ℝ))

theorem contDiffOn_rootGapFactor (hn : 0 < n) : ContDiffOn ℝ ∞ (rootGapFactor n) (Ici 0) :=
  contDiffOn_const.div (contDiffOn_powerJac_root n (mul_pos zero_lt_two hn))
    (fun _ _ => (powerJac_pos hn _).ne')

theorem rootGapFactor_pos (hn : 0 < n) (r : ℝ) : 0 < rootGapFactor n r :=
  div_pos (Nat.cast_pos.mpr hn) (powerJac_pos hn _)

@[simp] theorem rootGapFactor_zero (n : ℕ) : rootGapFactor n 0 = (n : ℝ)⁻¹ := by
  simp [rootGapFactor, gapInv, sq, div_mul_eq_div_div]

private theorem gap_double (t : ℝ) : gap (2 * t) = (2 * sinh t) ^ 2 := by
  rw [gap, cosh_two_mul, mul_pow, sinh_sq]
  ring

theorem rootGapFactor_sq (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    rootGapFactor n r ^ 2 * r = gap (gapInv r / n) := by
  let t := gapInv r / ((2 * n : ℕ) : ℝ)
  have ht : 2 * t = gapInv r / n := by unfold t; push_cast; ring
  have hs : gap (2 * (n * t)) = r := by
    rw [mul_left_comm, ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), gap_gapInv hr]
  change (n / powerJac n t : ℝ) ^ 2 * r = _
  rw [← ht, ← hs, gap_double, gap_double, ← mul_pow]
  congr 1
  apply (div_mul_eq_mul_div _ _ _).trans
  rw [div_eq_iff (powerJac_pos hn _).ne', mul_comm (2 * sinh t), powerJac_mul, mul_comm]

end Langlands.KazhdanPatterson.KPArchRadial
