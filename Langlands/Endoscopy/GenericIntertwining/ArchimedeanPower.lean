import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Integrability of translated differences of archimedean power kernels -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RootFourier

open MeasureTheory Filter Asymptotics Bornology Set
open scoped Topology

variable {F : Type*} [NormedField F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A power of the norm times a unitary character, with no prescribed value at zero. -/
structure PowerKernel (K : F → ℂ) (a : ℝ) : Prop where
  measurable : Measurable K
  one : K 1 = 1
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → K (x * y) = K x * K y
  norm : ∀ x, x ≠ 0 → ‖K x‖ = ‖x‖ ^ a
  diff : DifferentiableAt ℝ K 1

namespace PowerKernel

variable {K : F → ℂ} {a : ℝ} (h : PowerKernel K a) (μ : Measure F) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ F] [BorelSpace F] in
include h in
theorem continuousOff : ContinuousOn K {0}ᶜ := by
  intro x hx
  change x ≠ 0 at hx
  have ht : Tendsto (fun y => y / x) (𝓝 x) (𝓝 1) := by
    simpa only [id_eq, div_self hx] using ((continuousAt_id (x := x)).div_const x).tendsto
  have hc : ContinuousAt (fun y => K x * K (y / x)) x := by
    change Tendsto _ _ (𝓝 (K x * K (x / x)))
    rw [div_self hx]
    exact tendsto_const_nhds.mul (h.diff.continuousAt.tendsto.comp ht)
  apply ContinuousAt.continuousWithinAt
  refine hc.congr ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  rw [← h.mul x _ hx (div_ne_zero hy hx), mul_div_cancel₀ _ hx]

include h in
theorem localInt (ha : -(Module.finrank ℝ F : ℝ) < a) : LocallyIntegrable K μ := by
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := -a) Module.finrank_pos
    (by linarith) ?_ h.measurable.aestronglyMeasurable
  filter_upwards [Measure.ae_ne μ (0 : F)] with x hx
  rw [h.norm x hx, neg_neg, one_mul]

include h in
theorem convolution_integrable (ha : -(Module.finrank ℝ F : ℝ) < a) (ha' : a ≤ 0)
    {f : F → ℂ} (hf : Continuous f) (hi : Integrable f μ) (b : F) :
    Integrable (fun x => K x * f (b - x)) μ := by
  have hs := isCompact_closedBall (0 : F) 1
  have hc : Continuous fun x => f (b - x) := hf.comp (continuous_const.sub continuous_id)
  have h₁ := ((h.localInt μ ha).integrableOn_isCompact hs).mul_continuousOn hc.continuousOn hs
  have h₂ : IntegrableOn (fun x => K x * f (b - x)) (Metric.closedBall 0 1)ᶜ μ := by
    refine (hi.comp_sub_left b).integrableOn.bdd_mul (c := 1) h.measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs.measurableSet.compl] with x hx
    have he : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
    rw [h.norm x (norm_pos_iff.mp (zero_lt_one.trans he))]
    exact Real.rpow_le_one_of_one_le_of_nonpos he.le ha'
  simpa using h₁.union h₂

omit [FiniteDimensional ℝ F] [BorelSpace F] in
include h in
private theorem decay (t : F) : difference t K =O[cobounded F] (fun x => ‖x‖ ^ (a - 1)) := by
  have ht : Tendsto (fun x : F => 1 - t / x) (cobounded F) (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using
      (tendsto_const_nhds (x := (1 : F))).sub (tendsto_inv₀_cobounded.const_mul t)
  obtain ⟨C, hC⟩ := isBigO_iff.mp h.diff.isBigO_sub
  refine isBigO_iff.mpr ⟨C * ‖t‖, ?_⟩
  filter_upwards [eventually_ne_cobounded (0 : F), ht.eventually hC,
    ht.eventually (eventually_ne_nhds one_ne_zero)] with x hx hb hy
  have hx' := norm_pos_iff.mpr hx
  have he : x - t = x * (1 - t / x) := by field_simp
  have hb' : ‖1 - K (1 - t / x)‖ ≤ C * (‖t‖ / ‖x‖) := by
    rw [norm_sub_rev]
    simpa only [h.one, sub_sub_cancel_left, norm_neg, norm_div] using hb
  rw [difference, he, h.mul x _ hx hy]
  calc
    _ = ‖x‖ ^ a * ‖1 - K (1 - t / x)‖ := by
      rw [← h.norm x hx, ← norm_mul, mul_sub, mul_one]
    _ ≤ ‖x‖ ^ a * (C * (‖t‖ / ‖x‖)) :=
      mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_sub_one hx'.ne']
      ring

private theorem power_tail {b : ℝ} (hb : b < -(Module.finrank ℝ F : ℝ)) :
    IntegrableAtFilter (fun x : F => ‖x‖ ^ b) (cocompact F) μ := by
  let f : ℝ → ℝ := (Ioi 1).indicator fun r => r ^ b
  have hi : Integrable (fun x : F => f ‖x‖) μ := by
    rw [integrable_fun_norm_addHaar μ (f := f)]
    have hd : 1 ≤ Module.finrank ℝ F := Module.finrank_pos
    have hc : ((Module.finrank ℝ F - 1 : ℕ) : ℝ) + b < -1 := by
      rw [Nat.cast_sub hd, Nat.cast_one]
      linarith
    have hh := (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt hc (zero_lt_one' ℝ))
    refine hh.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro r hr
    by_cases hr' : 1 < r
    · simp only [f, indicator_of_mem (mem_Ioi.mpr hr'), smul_eq_mul]
      rw [Real.rpow_add (zero_lt_one.trans hr'), Real.rpow_natCast]
    · simp [f, hr']
  refine ⟨(Metric.closedBall (0 : F) 1)ᶜ, (isCompact_closedBall _ _).compl_mem_cocompact,
    hi.integrableOn.congr_fun ?_ measurableSet_closedBall.compl⟩
  intro x hx
  have he : 1 < ‖x‖ := by simpa [Metric.mem_closedBall] using hx
  simp [f, he]

include h in
/-- One first difference suffices in the indicated open strip. -/
theorem integrable_difference (ha : -(Module.finrank ℝ F : ℝ) < a)
    (ha' : a < 1 - (Module.finrank ℝ F : ℝ)) (t : F) : Integrable (difference t K) μ := by
  have hl := h.localInt μ ha
  have htr : LocallyIntegrable (fun x => K (x - t)) μ := by
    rw [locallyIntegrable_iff]
    intro s hs
    exact ((measurePreserving_sub_right μ t).integrableOn_image
      (MeasurableEquiv.subRight t).measurableEmbedding).mp
        (hl.integrableOn_isCompact (hs.image (continuous_id.sub continuous_const)))
  have he : difference t K =O[cocompact F] (fun x => ‖x‖ ^ (a - 1)) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact h.decay t
  exact (hl.sub htr).integrable_of_isBigO_cocompact he (power_tail μ (by linarith))

include h in
/-- Evaluation on the common strip when the Fourier density is another
power kernel multiplied by a scalar. -/
theorem coefficient (ha : -(Module.finrank ℝ F : ℝ) < a)
    (ha' : a < 1 - (Module.finrank ℝ F : ℝ))
    {p : Pairing F} {L : F → ℂ} {b : ℝ} (hL : PowerKernel L b) {c : ℂ}
    (hM : p.Represents μ K (fun y => c * L y)) {t y : F} (hy : y ≠ 0) (ht : p.ψ t y ≠ 1)
    {f g : F → ℂ} (hf : Continuous f) (hi : Integrable f μ)
    (hg : ∀ b, g b = ∫ x, K x * f (b - x) ∂μ) :
    Integrable (difference t g) μ ∧ p.regularized μ t g y = c * L y * p.transform μ f y := by
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ F : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℝ F from Module.finrank_pos)
  exact p.regularized_convolution hM (h.integrable_difference μ ha ha' t)
    isClosed_singleton.isOpen_compl (continuousOn_const.mul hL.continuousOff) hy ht hi
    (h.convolution_integrable μ ha (by linarith) hf hi) hg

end PowerKernel
end Langlands.Endoscopy.GenericIntertwining.RootFourier
