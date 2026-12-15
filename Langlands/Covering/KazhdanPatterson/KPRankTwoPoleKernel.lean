import Langlands.Analysis.DixmierMalliavin.SmoothWeakLimit
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.RankTwoMoments

open MeasureTheory Filter Set
open scoped FourierTransform Topology Real

/-- The normalized pair of opposite oscillatory poles, with the removable
value prescribed by the Fourier transform of the cut-off interval. -/
def poleKernel (R : ℝ) : ℝ → ℂ := 𝓕 ((Ioc (-R) R).indicator fun _ => (1 : ℂ))

theorem poleKernel_eq {R s : ℝ} (hR : 0 ≤ R) (hs : s ≠ 0) :
    poleKernel R s = (Complex.exp (2 * π * Complex.I * R * s) -
      Complex.exp (-(2 * π * Complex.I * R * s))) / (2 * π * Complex.I * s) := by
  let c : ℂ := -(2 * π * Complex.I * s)
  have hc : c ≠ 0 := by
    have hp := Real.pi_ne_zero
    unfold c
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr hp)) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hs))
  have he (t : ℝ) : (↑(-2 * π * t * s) : ℂ) * Complex.I = c * t := by
    simp only [c, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  rw [poleKernel, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he, smul_eq_mul, ← indicator_mul_right _ (fun t : ℝ => Complex.exp (c * t)), mul_one]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hR),
    integral_exp_mul_complex hc]
  have h1 : c * (R : ℂ) = -(2 * π * Complex.I * R * s) := by unfold c; ring
  have h2 : c * ((-R : ℝ) : ℂ) = 2 * π * Complex.I * R * s := by rw [Complex.ofReal_neg]; unfold c; ring
  rw [h1, h2, show c = -(2 * π * Complex.I * s) from rfl, div_neg, ← neg_div, neg_sub]

variable {f : ℝ → ℂ}

theorem integral_mul_poleKernel (hf : Integrable f) {R : ℝ} (hR : 0 ≤ R) :
    (∫ s, f s * poleKernel R s) = ∫ t in -R..R, 𝓕 f t := by
  have hg : Integrable ((Ioc (-R) R).indicator fun _ => (1 : ℂ)) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  rw [poleKernel, ← Analysis.DixmierMalliavin.WeakLimit.integral_fourier_mul_eq hf hg,
    intervalIntegral.integral_of_le (neg_le_self hR)]
  simp_rw [← indicator_mul_right _ (𝓕 f), mul_one, integral_indicator measurableSet_Ioc]

theorem tendsto_integral_mul_poleKernel (hf : Integrable f) (hF : Integrable (𝓕 f))
    (h0 : ContinuousAt f 0) :
    Tendsto (fun R => ∫ s, f s * poleKernel R s) atTop (𝓝 (f 0)) := by
  have h := hf.fourierInv_fourier_eq hF h0
  simp only [Real.fourierInv_eq', inner_zero_right, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_smul] at h
  rw [← h]
  refine (intervalIntegral_tendsto_integral hF tendsto_neg_atTop_atBot tendsto_id).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact (integral_mul_poleKernel hf hR).symm

theorem norm_integral_mul_poleKernel_le (hf : Integrable f) (hF : Integrable (𝓕 f))
    {R : ℝ} (hR : 0 ≤ R) : ‖∫ s, f s * poleKernel R s‖ ≤ ∫ t, ‖𝓕 f t‖ := by
  rw [integral_mul_poleKernel hf hR, intervalIntegral.integral_of_le (neg_le_self hR)]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral hF.norm (ae_of_all _ fun _ => norm_nonneg _))

/-- The limit retains the value at zero on every line, with no countability
assumption on the indexing type. -/
theorem tendsto_tsum_mul_poleKernel {I : Type} {d : I → ℝ → ℂ}
    (hd : ∀ i, Integrable (d i)) (hF : ∀ i, Integrable (𝓕 (d i)))
    (h0 : ∀ i, ContinuousAt (d i) 0) (hs : Summable fun i => ∫ t, ‖𝓕 (d i) t‖) :
    Tendsto (fun R => ∑' i, ∫ s, d i s * poleKernel R s) atTop (𝓝 (∑' i, d i 0)) := by
  refine tendsto_tsum_of_dominated_convergence hs
    (fun i => tendsto_integral_mul_poleKernel (hd i) (hF i) (h0 i)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR i
  exact norm_integral_mul_poleKernel_le (hd i) (hF i) hR

theorem summable_poleValues {I : Type} {d : I → ℝ → ℂ}
    (hd : ∀ i, Integrable (d i)) (hF : ∀ i, Integrable (𝓕 (d i)))
    (h0 : ∀ i, ContinuousAt (d i) 0) (hs : Summable fun i => ∫ t, ‖𝓕 (d i) t‖) :
    Summable fun i => d i 0 := by
  refine hs.of_norm_bounded fun i => ?_
  apply le_of_tendsto (tendsto_integral_mul_poleKernel (hd i) (hF i) (h0 i)).norm
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact norm_integral_mul_poleKernel_le (hd i) (hF i) hR

end Langlands.KazhdanPatterson.RankTwoMoments
