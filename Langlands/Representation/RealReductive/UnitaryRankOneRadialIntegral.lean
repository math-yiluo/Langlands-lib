import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A moving-endpoint integral on the rank-one hyperbola

The right derivative at zero comes from the moving lower endpoint.
The change in the off-diagonal radius has a vanishing difference quotient
after integration.
-/

open Filter Function MeasureTheory Set Topology
open scoped NNReal

namespace Langlands.RealReductive

noncomputable section

/-- Radial integration on the positive branch \(r^2-\rho^2=t^2\), with
a fixed upper cutoff and \(t \ge 0\). -/
def unitaryRankOneRadialIntegral (f : ℝ × ℝ → ℂ) (R t : ℝ) : ℂ :=
  ∫ r in t..R, f (r, Real.sqrt (r ^ 2 - t ^ 2))

private theorem rankOne_radialGap_bounds {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r)
    (hr : 0 < r) :
    let d := r - Real.sqrt (r ^ 2 - t ^ 2)
    0 ≤ d ∧ d ≤ t ∧ d ≤ t ^ 2 / r := by
  let a := Real.sqrt (r ^ 2 - t ^ 2)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = r ^ 2 - t ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by gcongr))
  have har : a ≤ r := by
    change Real.sqrt (r ^ 2 - t ^ 2) ≤ r
    exact (Real.sqrt_le_iff.2 ⟨hr.le, by linarith [sq_nonneg t]⟩)
  have hra : r - t ≤ a := by
    exact (Real.le_sqrt (sub_nonneg.mpr htr) (sub_nonneg.mpr (by gcongr))).2
      (by nlinarith [mul_nonneg ht (sub_nonneg.mpr htr)])
  change 0 ≤ r - a ∧ r - a ≤ t ∧ r - a ≤ t ^ 2 / r
  refine ⟨sub_nonneg.mpr har, by linarith, (le_div_iff₀ hr).2 ?_⟩
  calc
    (r - a) * r ≤ (r - a) * (r + a) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha₀) (sub_nonneg.mpr har)
    _ = t ^ 2 := by nlinarith [ha₂]

private theorem tendsto_rankOne_radialIntegral_error {f : ℝ × ℝ → ℂ} (hf : Continuous f)
    {K : ℝ≥0} (hK : ∀ r, LipschitzWith K (fun a => f (r, a))) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => t⁻¹ • (unitaryRankOneRadialIntegral f R t -
      ∫ r in t..R, f (r, r))) (𝓝[>] 0) (𝓝 0) := by
  let H (t r : ℝ) :=
    (Ioi t).indicator (fun r => t⁻¹ • (f (r, Real.sqrt (r ^ 2 - t ^ 2)) - f (r, r))) r
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hnorm (t r : ℝ) (ht : 0 < t) (htr : t < r) :
      ‖H t r‖ ≤ (K : ℝ) ∧ ‖H t r‖ ≤ (K : ℝ) * (t / r) := by
    obtain ⟨h₀, h₁, h₂⟩ := rankOne_radialGap_bounds ht.le htr.le (ht.trans htr)
    have hdist :=
      (hK r).dist_le_mul (Real.sqrt (r ^ 2 - t ^ 2)) r
    rw [dist_eq_norm, Real.dist_eq, abs_sub_comm, abs_of_nonneg h₀] at hdist
    simp only [H, indicator_of_mem (show r ∈ Ioi t from htr), norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ht)]
    constructor
    · calc
        _ ≤ t⁻¹ * ((K : ℝ) * (r - Real.sqrt (r ^ 2 - t ^ 2))) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr ht.le)
        _ ≤ t⁻¹ * ((K : ℝ) * t) := by gcongr
        _ = _ := by field_simp
    · calc
        _ ≤ t⁻¹ * ((K : ℝ) * (r - Real.sqrt (r ^ 2 - t ^ 2))) :=
          mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr ht.le)
        _ ≤ t⁻¹ * ((K : ℝ) * (t ^ 2 / r)) := by gcongr
        _ = _ := by field_simp
  let ν := (volume : Measure ℝ).restrict (Ioc 0 R)
  have hlim : Tendsto (fun t => ∫ r, H t r ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← integral_zero ℝ (G := ℂ) (μ := ν)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ)) ?_ ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun t => ?_
      have hcontinuous : Continuous (fun r : ℝ =>
          t⁻¹ • (f (r, Real.sqrt (r ^ 2 - t ^ 2)) - f (r, r))) := by fun_prop
      exact (hcontinuous.measurable.indicator measurableSet_Ioi).aestronglyMeasurable
    · filter_upwards [htpos] with t ht
      exact Eventually.of_forall fun r => by
        by_cases htr : t < r
        · exact (hnorm t r ht htr).1
        · simp [H, htr]
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
      change Tendsto (fun t => H t r) (𝓝[>] (0 : ℝ)) (𝓝 0)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hgt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < r :=
        (eventually_lt_nhds hr.1).filter_mono nhdsWithin_le_nhds
      have hcontinuous : Continuous (fun t : ℝ => (K : ℝ) * (t / r)) := by fun_prop
      have htend : Tendsto (fun t : ℝ => (K : ℝ) * (t / r)) (𝓝 0)
          (𝓝 ((K : ℝ) * (0 / r))) := hcontinuous.tendsto 0
      simp only [zero_div, mul_zero] at htend
      exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (H t r))
        (by filter_upwards [htpos, hgt] with t ht htr using (hnorm t r ht htr).2)
        (htend.mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [htpos, (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds] with t ht htR
  have hset : Ioi t ∩ Ioc 0 R = Ioc t R := by
    ext r
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ht.trans h.1, h.2⟩⟩
  have h₁ : IntervalIntegrable (fun r => f (r, Real.sqrt (r ^ 2 - t ^ 2))) volume t R :=
    (hf.comp (continuous_id.prodMk
      ((continuous_id.pow 2).sub (continuous_const (y := t ^ 2))).sqrt)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun r : ℝ => f (r, r)) volume t R :=
    (hf.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _
  simp only [H, integral_indicator measurableSet_Ioi, ν, Measure.restrict_restrict measurableSet_Ioi,
    hset, integral_smul]
  rw [← intervalIntegral.integral_of_le htR.le, intervalIntegral.integral_sub h₁ h₂]
  rfl

/-- At the vertex the right derivative is the negative of the test value.
The test can be any continuous function uniformly Lipschitz in the
off-diagonal radius. -/
theorem hasDerivWithinAt_unitaryRankOneRadialIntegral {f : ℝ × ℝ → ℂ}
    (hf : Continuous f) {K : ℝ≥0} (hK : ∀ r, LipschitzWith K (fun a => f (r, a)))
    {R : ℝ} (hR : 0 < R) :
    HasDerivWithinAt (unitaryRankOneRadialIntegral f R) (-f (0, 0)) (Ici 0) 0 := by
  let B (t : ℝ) := ∫ r in t..R, f (r, r)
  have hC : Continuous (fun r : ℝ => f (r, r)) :=
    hf.comp (continuous_id.prodMk continuous_id)
  have hB : HasDerivAt B (-f (0, 0)) 0 :=
    intervalIntegral.integral_hasDerivAt_left (hC.intervalIntegrable _ _)
      hC.stronglyMeasurable.stronglyMeasurableAtFilter hC.continuousAt
  have h0 : unitaryRankOneRadialIntegral f R 0 = B 0 := by
    simp only [unitaryRankOneRadialIntegral, B]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    simp [Real.sqrt_sq hr.1]
  have hdiff := tendsto_rankOne_radialIntegral_error hf hK hR
  have hJ : HasDerivWithinAt (fun t => unitaryRankOneRadialIntegral f R t - B t) 0 (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
    change Tendsto (fun t => slope (fun u => unitaryRankOneRadialIntegral f R u - B u) 0 t)
      (𝓝[>] 0) (𝓝 0)
    simpa only [slope_def_module, sub_zero, h0, sub_self] using hdiff
  have heq : (fun t => unitaryRankOneRadialIntegral f R t - B t) + B =
      unitaryRankOneRadialIntegral f R :=
    funext fun _ => sub_add_cancel _ _
  simpa only [heq, zero_add] using hJ.add hB.hasDerivWithinAt

end

end Langlands.RealReductive
