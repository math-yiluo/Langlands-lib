import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Leading volumes of balls in local coordinates -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory
open scoped Topology ENNReal

namespace Langlands.Global.WeilSiegel

variable {E F G H X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {f : E → H} {g : F → H} {p : H → G}

/-- In the observed coordinates `p`, distances from the center agree with
parameter norms up to first order. The image can lie in a subspace. -/
def HasChartNorm (f : E → H) (p : H → G) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝 (0 : E), |‖p (f x)‖ - ‖x‖| ≤ δ * ‖x‖

theorem hasChartNorm_of_hasFDerivAt [NormedSpace ℝ E] [NormedSpace ℝ G]
    {A : E →L[ℝ] G} (h : HasFDerivAt (p ∘ f) A 0) (hz : p (f 0) = 0)
    (hi : ∀ x, ‖A x‖ = ‖x‖) : HasChartNorm f p := by
  intro δ hδ
  filter_upwards [h.isLittleO.def hδ] with x hx
  simp only [Function.comp_apply,hz,sub_zero] at hx
  have he' := abs_norm_sub_norm_le (p (f x)) (A x)
  rw [hi] at he'
  exact he'.trans hx

/-- The same filter of local images suffices even for charts on a level
set inside a larger space. -/
theorem HasChartNorm.eventually_image_ball_subset (hf : HasChartNorm f p)
    (hg : HasChartNorm g p) (he : map f (𝓝 0) ≤ map g (𝓝 0)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, f '' ball 0 r ⊆ g '' ball 0 (c * r) := by
  let δ := (c - 1) / (c + 1)
  have hcp : 0 < c + 1 := by linarith
  have hδ : 0 < δ := div_pos (by linarith) hcp
  have hδ' : δ < 1 := (div_lt_one hcp).mpr (by linarith)
  have heq : 1 + δ = (1 - δ) * c := by
    have := div_mul_cancel₀ (c - 1) hcp.ne'
    unfold δ
    linarith
  have hmem := he (image_mem_map (m := g) (hg δ hδ))
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (hf δ hδ) (mem_map.mp hmem))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with r hr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨hx',y,hy,hyx⟩ := hsub (ball_subset_ball (le_of_lt hr) hx)
  refine ⟨y,?_,hyx⟩
  change |‖p (f x)‖ - ‖x‖| ≤ δ * ‖x‖ at hx'
  change |‖p (g y)‖ - ‖y‖| ≤ δ * ‖y‖ at hy
  rw [hyx] at hy
  rw [mem_ball,dist_zero_right] at hx ⊢
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hδ'.le)
  calc
    _ ≤ ‖p (f x)‖ := by linarith [(abs_le.mp hy).1]
    _ ≤ (1 + δ) * ‖x‖ := by linarith [(abs_le.mp hx').2]
    _ < (1 + δ) * r := mul_lt_mul_of_pos_left hx (by linarith)
    _ = _ := by rw [heq,mul_assoc]

variable [MeasurableSpace H] [MeasurableSpace X] {μ : Measure H} {ν : Measure X}
  {n m : ℕ} {a b : ℝ}

/-- Leading mass coefficient of the images of shrinking open balls, with
respect to the `n`-th power of their radius. -/
def HasBallImageVolume (f : E → H) (μ : Measure H) (n : ℕ) (a : ℝ) : Prop :=
  (∀ᶠ r : ℝ in 𝓝[>] 0, μ (f '' ball 0 r) ≠ ∞) ∧
  Tendsto (fun r : ℝ => μ.real (f '' ball 0 r) / r ^ n) (𝓝[>] 0) (𝓝 a)

theorem HasBallImageVolume.prod {j : F → X} [SFinite ν] (hf : HasBallImageVolume f μ n a)
    (hj : HasBallImageVolume j ν m b) :
    HasBallImageVolume (Prod.map f j) (μ.prod ν) (n + m) (a * b) := by
  have he (r : ℝ) : Prod.map f j '' ball 0 r = (f '' ball 0 r) ×ˢ (j '' ball 0 r) := by
    rw [← prodMap_image_prod,ball_prod_same]
    rfl
  constructor
  · filter_upwards [hf.1,hj.1] with r hr hr'
    rw [he,Measure.prod_prod]
    exact ENNReal.mul_ne_top hr hr'
  · apply (hf.2.mul hj.2).congr'
    filter_upwards with r
    simp only [he,measureReal_prod_prod,pow_add,div_mul_div_comm]

private theorem tendsto_mul_radius {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_const_nhds (x := c)).mul
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hc hr

theorem HasBallImageVolume.tendsto_mul (hf : HasBallImageVolume f μ n a)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => μ.real (f '' ball 0 (c * r)) / r ^ n) (𝓝[>] 0) (𝓝 (a * c ^ n)) := by
  apply ((hf.2.comp (tendsto_mul_radius hc)).mul_const (c ^ n)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change μ.real (f '' ball 0 (c * r)) / (c * r) ^ n * c ^ n = _
  rw [mul_pow,mul_comm (c ^ n),← div_div,div_mul_cancel₀ _ (pow_ne_zero n hc.ne')]

omit [MeasurableSpace H] in
private theorem eventually_scaled_subset (hf : HasChartNorm f p) (hg : HasChartNorm g p)
    (he : map f (𝓝 0) ≤ map g (𝓝 0)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, f '' ball 0 (c⁻¹ * r) ⊆ g '' ball 0 r := by
  have hc' : 0 < c := by linarith
  filter_upwards [(tendsto_mul_radius (inv_pos.mpr hc')).eventually
    (hf.eventually_image_ball_subset hg he hc)] with r hr
  rwa [mul_inv_cancel_left₀ hc'.ne'] at hr

/-- Transfer the leading volume through the common first-order coordinates.
No measure on the coordinate space `G` is needed. -/
theorem HasBallImageVolume.transfer (h : HasBallImageVolume f μ n a)
    (hf : HasChartNorm f p) (hg : HasChartNorm g p) (he : map f (𝓝 0) = map g (𝓝 0)) :
    HasBallImageVolume g μ n a := by
  have hfinite : ∀ᶠ r : ℝ in 𝓝[>] 0, μ (g '' ball 0 r) ≠ ∞ := by
    filter_upwards [hg.eventually_image_ball_subset hf he.ge (show (1:ℝ) < 2 by norm_num),
      (tendsto_mul_radius (show (0:ℝ) < 2 by norm_num)).eventually h.1] with r hr hfin
    exact (lt_of_le_of_lt (measure_mono hr) hfin.lt_top).ne
  refine ⟨hfinite,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro u hu
    have hlim : Tendsto (fun c : ℝ => a * (c⁻¹) ^ n) (𝓝[>] 1) (𝓝 a) := by
      have hc : ContinuousAt (fun c : ℝ => a * (c⁻¹) ^ n) 1 := by fun_prop (disch := norm_num)
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 1)
    obtain ⟨c,hc,hc'⟩ := (Filter.Eventually.and (f := 𝓝[>] (1 : ℝ)) self_mem_nhdsWithin (hlim.eventually (lt_mem_nhds hu))).exists
    have hc₁ : 1 < c := hc
    have hc₀ : 0 < c := by linarith
    filter_upwards [self_mem_nhdsWithin,hfinite,eventually_scaled_subset hf hg he.le hc₁,
      (h.tendsto_mul (inv_pos.mpr hc₀)).eventually (lt_mem_nhds hc')] with r hr hfin hsub hlt
    exact lt_of_lt_of_le hlt (div_le_div_of_nonneg_right (measureReal_mono hsub hfin)
      (pow_nonneg (le_of_lt hr) n))
  · intro u hu
    have hlim : Tendsto (fun c : ℝ => a * c ^ n) (𝓝[>] 1) (𝓝 a) := by
      have hc : ContinuousAt (fun c : ℝ => a * c ^ n) 1 := by fun_prop (disch := norm_num)
      simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Ioi 1)
    obtain ⟨c,hc,hc'⟩ := (Filter.Eventually.and (f := 𝓝[>] (1 : ℝ)) self_mem_nhdsWithin (hlim.eventually (gt_mem_nhds hu))).exists
    have hc₁ : 1 < c := hc
    have hc₀ : 0 < c := by linarith
    filter_upwards [self_mem_nhdsWithin,(tendsto_mul_radius hc₀).eventually h.1,
      hg.eventually_image_ball_subset hf he.ge hc₁,
      (h.tendsto_mul hc₀).eventually (gt_mem_nhds hc')] with r hr hfin hsub hlt
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (measureReal_mono hsub hfin)
      (pow_nonneg (le_of_lt hr) n)) hlt

theorem hasBallImageVolume_id [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (η : Measure E) [η.IsAddHaarMeasure] :
    HasBallImageVolume id η (Module.finrank ℝ E) (η.real (ball 0 1)) := by
  constructor
  · filter_upwards with r
    rw [image_id]
    exact measure_ball_ne_top
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    rw [image_id,measureReal_def,measureReal_def,Measure.addHaar_ball_of_pos η 0 hr',
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr'.le _),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hr'.ne')]

end Langlands.Global.WeilSiegel
