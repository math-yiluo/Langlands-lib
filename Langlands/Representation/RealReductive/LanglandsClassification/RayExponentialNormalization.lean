import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Comparing exponential normalizations on a ray

A nonzero normalized limit determines the real growth rate against any bounded
normalization. A second convergent normalization at the same real growth rate
then determines the full complex exponent.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

open Filter Topology

/-- Scalar comparison of the real growth bound and the complex exponent
in the argument for disjointness of Langlands quotients. -/
def RayExponentialNormalizationStatement : Prop :=
  ∀ (f : ℝ → ℂ) (z w a : ℂ), a ≠ 0 →
    Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * z) * f t) atTop (𝓝 a) →
    ((∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ‖Complex.exp (-(t : ℂ) * w) * f t‖ ≤ C) →
      z.re ≤ w.re) ∧
    (z.re = w.re → ∀ b : ℂ,
      Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ) * w) * f t) atTop (𝓝 b) →
      z = w)

theorem rayExponentialNormalization : RayExponentialNormalizationStatement := by
  intro f z w a ha hz
  constructor
  · rintro ⟨C, hC⟩
    by_contra! hlt
    have hdecay : Tendsto (fun t : ℝ => Real.exp (t * (w.re - z.re)) * C) atTop (𝓝 0) := by
      simpa only [zero_mul, Function.comp_apply, id_eq] using
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt))).mul_const C
    have hbound : ∀ᶠ t : ℝ in atTop,
        ‖Complex.exp (-(t : ℂ) * z) * f t‖ ≤ Real.exp (t * (w.re - z.re)) * C := by
      filter_upwards [hC] with t ht
      have hfactor : Complex.exp (-(t : ℂ) * z) * f t =
          Complex.exp ((t : ℂ) * (w - z)) * (Complex.exp (-(t : ℂ) * w) * f t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        ring
      rw [hfactor, norm_mul, Complex.norm_exp]
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re] using
        mul_le_mul_of_nonneg_left ht (Real.exp_pos (((t : ℂ) * (w - z)).re)).le
    exact ha (tendsto_nhds_unique hz (squeeze_zero_norm' hbound hdecay))
  · intro hre b hw
    have hExp : Tendsto (fun t : ℝ => Complex.exp ((t : ℂ) * (z - w))) atTop (𝓝 (b / a)) := by
      refine (hw.div hz ha).congr' ?_
      filter_upwards [hz.eventually_ne ha] with t ht
      change (Complex.exp (-(t : ℂ) * w) * f t) /
        (Complex.exp (-(t : ℂ) * z) * f t) = Complex.exp ((t : ℂ) * (z - w))
      apply (div_eq_iff ht).2
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    have hNorm : ‖b / a‖ = 1 := by
      refine tendsto_nhds_unique hExp.norm (tendsto_const_nhds.congr' ?_)
      exact Eventually.of_forall fun t => by
        simp [Complex.norm_exp, Complex.mul_re, Complex.sub_re, hre]
    have hNonzero : b / a ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hNorm
      exact zero_ne_one hNorm
    have hPeriod (s : ℝ) : Complex.exp ((s : ℂ) * (z - w)) = 1 := by
      have hTranslate := hExp.comp (tendsto_atTop_add_const_right atTop s tendsto_id)
      have hMul : Tendsto
          (fun t : ℝ => Complex.exp (((t + s : ℝ) : ℂ) * (z - w)))
          atTop (𝓝 ((b / a) * Complex.exp ((s : ℂ) * (z - w)))) := by
        refine (hExp.mul_const _).congr' (Eventually.of_forall fun t => ?_)
        change Complex.exp ((t : ℂ) * (z - w)) * Complex.exp ((s : ℂ) * (z - w)) =
          Complex.exp (((t + s : ℝ) : ℂ) * (z - w))
        rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
      exact mul_left_cancel₀ hNonzero
        ((tendsto_nhds_unique hMul hTranslate).trans (mul_one _).symm)
    have hDeriv : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (z - w))) (z - w) 0 := by
      simpa [Algebra.smul_def] using ((hasDerivAt_id (0 : ℝ)).smul_const (z - w)).cexp
    rw [show (fun t : ℝ => Complex.exp ((t : ℂ) * (z - w))) = fun _ => 1 from funext hPeriod]
      at hDeriv
    exact sub_eq_zero.mp (hDeriv.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ)))

end Langlands.RealReductive
