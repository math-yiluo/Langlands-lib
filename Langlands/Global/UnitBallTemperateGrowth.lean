import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.MeasureTheory.Integral.Prod

/-! # Temperate growth from uniform local mass bounds -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The weight at the second point truncated to pairs at distance less than one. -/
def unitBallKernel (k : ℕ) : E × E → ℝ :=
  {p : E × E | dist p.1 p.2 < 1}.indicator (fun p => (1 + ‖p.2‖) ^ (-(k : ℝ)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem weight_le (k : ℕ) (x y : E) (h : y ∈ ball x 1) :
    (1 + ‖x‖) ^ (-(k : ℝ)) ≤ 2 ^ k * (1 + ‖y‖) ^ (-(k : ℝ)) := by
  have hy : 1 + ‖y‖ ≤ 2 * (1 + ‖x‖) := by
    have := dist_triangle y x 0
    rw [dist_zero_right, dist_zero_right] at this
    rw [mem_ball] at h
    linarith [norm_nonneg x]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
  rw [mul_comm _ ((2 : ℝ) ^ k), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hy _

/-- If all open unit balls have uniformly bounded mass, the measure has
an integrable negative power weight. -/
theorem hasTemperateGrowth_of_unitBall (μ : Measure E)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ x, μ (ball x 1) ≤ C) : μ.HasTemperateGrowth := by
  have : IsLocallyFiniteMeasure μ := ⟨fun x => ⟨ball x 1, ball_mem_nhds x zero_lt_one,
    (h x).trans_lt (lt_top_iff_ne_top.mpr hC)⟩⟩
  let ν : Measure E := Measure.addHaar
  let k := ν.integrablePower
  let f := fun y : E => (1 + ‖y‖) ^ (-(k : ℝ))
  have hf : Integrable f ν := ν.integrable_pow_neg_integrablePower
  have hfm : Measurable f := by unfold f; fun_prop
  have hm : Measurable (unitBallKernel (E := E) k) :=
    (hfm.comp measurable_snd).indicator (measurableSet_lt (measurable_fst.dist measurable_snd)
      measurable_const)
  have hxy (x y : E) : unitBallKernel k (x,y) = (ball y 1).indicator (fun _ => f y) x := rfl
  have hi : Integrable (unitBallKernel k) (μ.prod ν) := by
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    constructor
    · refine ae_of_all _ fun y => ?_
      simp_rw [hxy]
      exact (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (h y |>.trans_lt (lt_top_iff_ne_top.mpr hC)).ne)
    · apply (hf.norm.const_mul C.toReal).mono'
        (hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable)
      refine ae_of_all _ fun y => ?_
      simp_rw [hxy, norm_indicator_eq_indicator_norm]
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC (h y)) (norm_nonneg _)
  let V := ν.real (ball (0 : E) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos ν 0 zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨k, ((hi.integral_prod_left.const_mul ((2 : ℝ) ^ k)).div_const V).mono'
    hfm.aestronglyMeasurable ?_⟩
  refine ae_of_all _ fun x => ?_
  have hx : (fun y => unitBallKernel k (x,y)) = (ball x 1).indicator f := by
    funext y
    simp only [unitBallKernel, indicator, mem_ofPred_eq, mem_ball, dist_comm x y, f]
  change ‖f x‖ ≤ 2 ^ k * (∫ y, unitBallKernel k (x,y) ∂ν) / V
  rw [hx, integral_indicator measurableSet_ball, le_div_iff₀ hV, mul_comm _ V,
    show V = ν.real (ball x 1) from (ν.addHaar_real_ball_center x 1).symm,
    ← smul_eq_mul, ← setIntegral_const, ← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    (hf.const_mul _).integrableOn measurableSet_ball ?_
  intro y hy
  rw [Real.norm_of_nonneg (show 0 ≤ f x by unfold f; positivity)]
  exact weight_le k x y hy

end Langlands.Global.WeilSiegel
