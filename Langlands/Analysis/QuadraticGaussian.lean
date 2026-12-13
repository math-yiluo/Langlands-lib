import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Pi

/-! # Diagonal Gaussian kernels and Fourier pairing under dilation -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.QuadraticPhase

open MeasureTheory Filter Complex
open scoped Real Topology FourierTransform RealInnerProductSpace

variable {ι : Type} [Fintype ι]

def kernel (b : ι → ℂ) (x : EuclideanSpace ℝ ι) : ℂ :=
  exp (-∑ i, b i * (x i : ℂ) ^ 2)

def factor (b : ι → ℂ) : ℂ := ∏ i, (π / b i) ^ (1 / 2 : ℂ)

def dual (b : ι → ℂ) (i : ι) : ℂ := (π : ℂ) ^ 2 / b i

variable {b : ι → ℂ}

lemma kernel_integrable (hb : ∀ i, 0 < (b i).re) : Integrable (kernel b) := by
  rw [← (PiLp.volume_preserving_toLp ι).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simpa [Function.comp_def, kernel] using
    GaussianFourier.integrable_cexp_neg_sum_mul_add hb (fun _ => 0)

lemma kernel_fourier (hb : ∀ i, 0 < (b i).re) (y : EuclideanSpace ℝ ι) :
    𝓕 (kernel b) y = factor b * kernel (dual b) y := by
  let c : ι → ℂ := fun i => -2 * π * I * y i
  rw [Real.fourier_eq', ← (PiLp.volume_preserving_toLp ι).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine Eq.trans ?_ ((GaussianFourier.integral_cexp_neg_sum_mul_add hb c).trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [smul_eq_mul, kernel, ← exp_add, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, ofReal_mul, ofReal_sum]
    rw [add_comm]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, c]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  · rw [Finset.prod_mul_distrib, ← exp_sum]
    unfold factor kernel
    rw [← Finset.sum_neg_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, dual, mul_pow, I_sq]
    ring

lemma scaled_pairing {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (s : ℝ) :
    (∫ x, f x * 𝓕 g (s • x)) = ∫ y, 𝓕 f (s • y) * g y := by
  let L := s • innerₗ V
  have hL : Continuous fun p : V × V => L p.1 p.2 := continuous_const.mul continuous_inner
  have h (a : V → ℂ) (y : V) :
      VectorFourier.fourierIntegral Real.fourierChar volume L a y = 𝓕 a (s • y) := by
    simp [Real.fourier_eq, VectorFourier.fourierIntegral, L, inner_smul_right]
  have hfL : L.flip = L := by
    ext x y
    simp [L, real_inner_comm]
  simpa only [smul_eq_mul, hfL, h] using
    (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := L)
      Real.continuous_fourierChar hL hf hg).symm

lemma norm_kernel_le (hb : ∀ i, 0 ≤ (b i).re) (x : EuclideanSpace ℝ ι) :
    ‖kernel b x‖ ≤ 1 := by
  rw [kernel, norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos, re_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [← ofReal_pow, mul_re, ofReal_im, ofReal_re, mul_zero, sub_zero]
  exact mul_nonneg (hb i) (sq_nonneg _)

omit [Fintype ι] in
lemma dual_nonneg (hb : ∀ i, 0 ≤ (b i).re) (i : ι) : 0 ≤ (dual b i).re := by
  rw [dual, ← ofReal_pow, div_re, ofReal_im, ofReal_re, zero_mul, zero_div, add_zero]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (hb i)) (normSq_nonneg _)

lemma factor_ne (hb : ∀ i, (b i).im ≠ 0) : factor b ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => cpow_ne_zero_iff.mpr (Or.inl ?_)
  exact div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (fun h => hb i (by rw [h, zero_im]))

lemma factor_continuousAt (hb : ∀ i, (b i).im ≠ 0) : ContinuousAt factor b := by
  unfold ContinuousAt factor
  apply tendsto_finsetProd
  intro i _
  have h : b i ≠ 0 := fun h => hb i (by rw [h, zero_im])
  refine ContinuousAt.cpow (continuousAt_const.div (continuous_apply i).continuousAt h)
    continuousAt_const (mem_slitPlane_iff.mpr (.inr ?_))
  simp only [div_im, ofReal_im, ofReal_re, zero_mul, zero_div, zero_sub, neg_ne_zero]
  exact div_ne_zero (mul_ne_zero Real.pi_ne_zero (hb i)) (mt normSq_eq_zero.mp h)

end Langlands.Analysis.QuadraticPhase
