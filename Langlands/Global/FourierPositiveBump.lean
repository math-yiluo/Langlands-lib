import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Smooth compact tests with nonnegative Fourier transforms -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open scoped Convolution ComplexConjugate ContDiff

namespace Langlands.Global.WeilSiegel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The Fourier integral is nonnegative for each continuous character. -/
def HasNonnegativeFourier (p : E → ℝ) : Prop :=
  ∀ χ : E → Circle, Continuous χ → (∀ x y, χ (x + y) = χ x * χ y) →
    ∃ r : ℝ, 0 ≤ r ∧ (∫ x, (p x : ℂ) * (χ x : ℂ) ∂μ) = (r : ℂ)

variable [μ.IsAddHaarMeasure]

local notation "L" => ContinuousLinearMap.mul ℝ ℝ
local notation "M" => ContinuousLinearMap.mul ℝ ℂ

theorem hasNonnegativeFourier_autocorrelation (f : E → ℝ) (hc : Continuous f)
    (hs : HasCompactSupport f) : HasNonnegativeFourier μ (f ⋆[L, μ] (fun x => f (-x))) := by
  intro χ hχ ha
  let g := fun x => (f x : ℂ) * (χ x : ℂ)
  let h := fun x => conj (g (-x))
  have hg : Continuous g := (Complex.continuous_ofReal.comp hc).mul (continuous_subtype_val.comp hχ)
  have hgs : HasCompactSupport g := (hs.comp_left Complex.ofReal_zero).mul_right
  have hhi : Integrable h μ := (Complex.continuous_conj.comp (hg.comp continuous_neg)).integrable_of_hasCompactSupport
    ((hgs.comp_homeomorph (Homeomorph.neg E)).comp_left (map_zero _))
  have h0 : χ 0 = 1 := by simpa using (mul_left_cancel (a := χ 0) (b := χ 0) (c := 1)
    (by simpa only [zero_add, mul_one] using (ha 0 0).symm))
  have hn (x) : χ (-x) = (χ x)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← ha, neg_add_cancel, h0]
  have hh (x) : h x = (f (-x) : ℂ) * (χ x : ℂ) := by
    simp only [h, g, hn, Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  have he (x) : ((f ⋆[L, μ] (fun y => f (-y))) x : ℂ) * (χ x : ℂ) = (g ⋆[M, μ] h) x := by
    simp only [convolution_def, ContinuousLinearMap.mul_apply', ← integral_complex_ofReal, ← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      dsimp only
      rw [hh, Complex.ofReal_mul]
      have hx : (χ x : ℂ) = (χ y : ℂ) * (χ (x - y) : ℂ) := by
        rw [← Circle.coe_mul, ← ha, add_sub_cancel]
      rw [hx]
      unfold g
      ring
  refine ⟨‖∫ x, g x ∂μ‖ ^ 2, sq_nonneg _, ?_⟩
  simp_rw [he]
  rw [integral_convolution M (hg.integrable_of_hasCompactSupport hgs) hhi,
    ContinuousLinearMap.mul_apply']
  have he' : (∫ x, h x ∂μ) = conj (∫ x, g x ∂μ) := by
    unfold h
    rw [integral_conj, integral_neg_eq_self]
  rw [he', Complex.mul_conj', Complex.ofReal_pow]

/-- A nonnegative smooth compact function, positive on the prescribed compact
set and with nonnegative Fourier transform for the specified Haar measure. -/
theorem exists_fourier_positive_bump {K : Set E} (hK : IsCompact K) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ HasCompactSupport p ∧ (∀ x, 0 ≤ p x) ∧
      (∀ x ∈ K, 0 < p x) ∧ HasNonnegativeFourier μ p := by
  have hk := hK.insert (0 : E)
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball 0
  obtain ⟨f, hf, hn, hs, ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_ball hk.isClosed hr
  have hfs : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E) r) (hs ▸ ball_subset_closedBall)
  have hnn (x) := (hn (mem_range_self x)).1
  have hs' : HasCompactSupport (fun x => f (-x)) := hfs.comp_homeomorph (Homeomorph.neg E)
  refine ⟨f ⋆[L, μ] (fun x => f (-x)), hs'.contDiff_convolution_right L
    (hf.continuous.integrable_of_hasCompactSupport hfs).locallyIntegrable (hf.comp contDiff_neg),
    hfs.convolution L hs', fun x => integral_nonneg (fun y => mul_nonneg (hnn y) (hnn _)),
    fun x hx => ?_, hasNonnegativeFourier_autocorrelation μ f hf.continuous hfs⟩
  have hc : Continuous (fun y => f y * f (-(x - y))) := by fun_prop
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hfs.mul_right
    (fun y => mul_nonneg (hnn y) (hnn _)) (x := x) (by
      simp [(ho x).mp (mem_insert_of_mem _ hx), (ho 0).mp (mem_insert _ _)])

/-- In a hyperbolic pair, a cutoff of the first factor can only decrease the
absolute phase integral if the second factor has nonnegative Fourier transform. -/
theorem HasNonnegativeFourier.norm_integral_cutoff {p : E → ℝ} (hp : HasNonnegativeFourier μ p)
    (hc : Continuous p) (hs : HasCompactSupport p) (q : E → ℝ) (hq : Continuous q)
    (hqs : HasCompactSupport q) (hn : ∀ y, 0 ≤ q y) (u : E → ℝ)
    (hu : Continuous u) (hb : ∀ y, u y ∈ Icc (0 : ℝ) 1) (χ : E → E → Circle)
    (hχ : Continuous fun z : E × E => χ z.1 z.2)
    (ha : ∀ y x z, χ y (x + z) = χ y x * χ y z) :
    ‖∫ z, ((u z.1 * q z.1 * p z.2 : ℝ) : ℂ) * (χ z.1 z.2 : ℂ) ∂μ.prod μ‖ ≤
      ‖∫ z, ((q z.1 * p z.2 : ℝ) : ℂ) * (χ z.1 z.2 : ℂ) ∂μ.prod μ‖ := by
  have hi (v : E → ℝ) (hv : Continuous v) (hvs : HasCompactSupport v) :
      Integrable (fun z : E × E => ((v z.1 * p z.2 : ℝ) : ℂ) * (χ z.1 z.2 : ℂ)) (μ.prod μ) := by
    refine (Complex.continuous_ofReal.comp ((hv.comp continuous_fst).mul
      (hc.comp continuous_snd)) |>.mul (continuous_subtype_val.comp hχ)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (hvs.isCompact.prod hs.isCompact) ?_
    intro z hz
    exact ⟨subset_tsupport _ (fun h => hz (by simp [h])),
      subset_tsupport _ (fun h => hz (by simp [h]))⟩
  let F := fun y => ∫ x, (p x : ℂ) * (χ y x : ℂ) ∂μ
  have hF (y) : ‖F y‖ = (F y).re := by
    obtain ⟨r, hr, he⟩ := hp (χ y) (hχ.comp (continuous_const.prodMk continuous_id')) (ha y)
    unfold F
    rw [he, Complex.norm_real, Real.norm_of_nonneg hr, Complex.ofReal_re]
  have he (v : E → ℝ) (y : E) :
      (∫ x, ((v y * p x : ℝ) : ℂ) * (χ y x : ℂ) ∂μ) = (v y : ℂ) * F y := by
    simp only [F, Complex.ofReal_mul, mul_assoc, integral_const_mul]
  have hj : Integrable (fun y => (q y : ℂ) * F y) μ := by
    simpa only [he] using (hi q hq hqs).integral_prod_left
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [integral_prod _ (hi (fun y => u y * q y) (hu.mul hq) hqs.mul_left),
    integral_prod _ (hi q hq hqs)]
  simp_rw [he]
  refine le_trans ?_ (integral_re hj).le
  apply norm_integral_le_of_norm_le hj.re
  refine ae_of_all _ fun y => ?_
  rw [he (fun y => u y * q y), norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hb y).1 (hn y))]
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hF]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hn y) (hb y).2) (norm_nonneg _)

end Langlands.Global.WeilSiegel
