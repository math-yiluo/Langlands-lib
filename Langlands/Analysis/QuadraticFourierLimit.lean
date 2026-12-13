import Langlands.Analysis.QuadraticGaussian
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Removing damping and shrinking the Fourier argument -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.QuadraticPhase

open MeasureTheory Filter
open scoped Real Topology FourierTransform ContDiff

variable {ι : Type} [Fintype ι]

lemma kernel_limit (B : ℝ → ι → ℂ) (S : ℝ → ℝ)
    (hB : ContinuousAt B 0) (hS : ContinuousAt S 0)
    (h : ∀ t : ℝ, 0 < t → ∀ i, 0 ≤ (B t i).re)
    {f : EuclideanSpace ℝ ι → ℂ} (hf : Integrable f) :
    Tendsto (fun t => ∫ x, kernel (B t) (S t • x) * f x) (𝓝[>] 0)
      (𝓝 (∫ x, kernel (B 0) (S 0 • x) * f x)) := by
  have hc : Continuous (fun p : (ι → ℂ) × EuclideanSpace ℝ ι => kernel p.1 p.2) := by
    unfold kernel
    fun_prop
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · filter_upwards with t
    have hm : Continuous fun x => kernel (B t) (S t • x) := by
      unfold kernel
      fun_prop
    exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_kernel_le (h t ht) _)
  · exact hf.norm
  · filter_upwards with x
    have hd : ContinuousAt (fun t => (B t, S t • x)) 0 := hB.prodMk_nhds (hS.smul continuousAt_const)
    have he : ContinuousAt (fun t => kernel (B t) (S t • x)) 0 :=
      hc.continuousAt.comp (f := fun t => (B t, S t • x)) hd
    exact (he.mul (continuousAt_const (y := f x))).continuousWithinAt

variable {b : ι → ℂ}

lemma boundary_pairing (hb : ∀ i, (b i).im ≠ 0) (hr : ∀ i, (b i).re = 0)
    {g : EuclideanSpace ℝ ι → ℂ} (hg : Integrable g) (s : ℝ)
    (ha : Integrable fun x => 𝓕 g (s • x)) :
    (∫ x, kernel b x * 𝓕 g (s • x)) = factor b * ∫ y, kernel (dual b) (s • y) * g y := by
  let B : ℝ → ι → ℂ := fun t i => t + b i
  have h0 : B 0 = b := by funext i; simp [B]
  have hB : ContinuousAt B 0 := by unfold B; fun_prop
  have hp (t : ℝ) (ht : 0 < t) (i : ι) : 0 < (B t i).re := by simpa [B, hr]
  have hD : ContinuousAt (fun t => dual (B t)) 0 := by
    apply continuousAt_pi.mpr
    intro i
    refine continuousAt_const.div (continuousAt_pi.mp hB i) ?_
    rw [h0]
    exact fun h => hb i (by rw [h, Complex.zero_im])
  have h₁ := kernel_limit B (fun _ => 1) hB continuousAt_const
    (fun t ht i => (hp t ht i).le) ha
  have h₂ := kernel_limit (fun t => dual (B t)) (fun _ => s) hD continuousAt_const
    (fun t ht => dual_nonneg (fun i => (hp t ht i).le)) hg
  have h₃ : ContinuousAt (fun t => factor (B t)) 0 :=
    (factor_continuousAt (b := B 0) (by rwa [h0])).comp hB
  have h₄ := (h₃.continuousWithinAt (s := Set.Ioi 0)).tendsto.mul h₂
  simp only [one_smul, h0] at h₁ h₄
  refine tendsto_nhds_unique (h₁.congr' ?_) h₄
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [scaled_pairing (kernel_integrable (hp t ht)) hg, ← integral_const_mul]
  simp only [kernel_fourier (hp t ht), mul_assoc]

lemma diagonal_limit (hb : ∀ i, (b i).im ≠ 0) (hr : ∀ i, (b i).re = 0)
    {a : EuclideanSpace ℝ ι → ℂ} (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    Tendsto (fun s : ℝ => ∫ x, kernel b x * a (s • x)) (𝓝[>] 0)
      (𝓝 (factor b * a 0)) := by
  let g : EuclideanSpace ℝ ι → ℂ :=
    ⇑(𝓕⁻ (hc.toSchwartzMap ha) : SchwartzMap (EuclideanSpace ℝ ι) ℂ)
  have hg : Integrable g := (𝓕⁻ (hc.toSchwartzMap ha)).integrable
  have he : 𝓕 g = a := by
    unfold g
    rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
    rfl
  have h0 : (∫ x, g x) = a 0 := by
    simpa [Real.fourier_eq] using congrFun he 0
  have h := kernel_limit (fun _ => dual b) id continuousAt_const continuousAt_id
    (fun _ _ => dual_nonneg (fun i => (hr i).ge)) hg
  simp only [id_eq, zero_smul, show kernel (dual b) 0 = 1 by simp [kernel], one_mul, h0] at h
  apply (h.const_mul (factor b)).congr'
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hi : Integrable fun x => 𝓕 g (s • x) := by
    rw [he]
    exact (ha.continuous.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hs.ne')
  simpa only [he] using (boundary_pairing hb hr hg s hi).symm

end Langlands.Analysis.QuadraticPhase
