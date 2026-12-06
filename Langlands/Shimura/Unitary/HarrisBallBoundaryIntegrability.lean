import Langlands.Shimura.Unitary.HarrisBallMeasure
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # Integrability of boundary powers for invariant ball measure -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura

open MeasureTheory Set
open scoped ENNReal

private theorem integrableOn_one_sub_sq_rpow (n : ℕ) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun t : ℝ => t ^ n * (1 - t ^ 2) ^ s) (Ioo 0 1) := by
  let a := min s 0
  have ha : -1 < a := lt_min hs (by norm_num)
  have hI : IntervalIntegrable (fun t : ℝ => t ^ a) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr ha)
  have hI' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ a) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hI.comp_sub_left 1).symm
  have hg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < 1 - t ^ 2 :=
    sub_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr ht.2) (add_pos zero_lt_one ht.1)])
  have hc : ContinuousOn (fun t : ℝ => t ^ n * (1 - t ^ 2) ^ s) (Ioo 0 1) := by
    apply (continuous_id.pow n).continuousOn.mul
    exact (continuous_const.sub (continuous_id.pow 2)).continuousOn.rpow_const
      (fun t ht => Or.inl (hg t ht).ne')
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hI').mono'
    (hc.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hab : 1 - t ≤ 1 - t ^ 2 :=
    sub_le_sub_left (by nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1.le)]) _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le _) (Real.rpow_nonneg (hg t ht).le _))]
  calc
    _ ≤ (1 - t ^ 2) ^ s :=
      mul_le_of_le_one_left (Real.rpow_nonneg (hg t ht).le _) (pow_le_one₀ ht0.le ht1.le)
    _ ≤ (1 - t ^ 2) ^ a :=
      Real.rpow_le_rpow_of_exponent_ge (hg t ht) (sub_le_self _ (sq_nonneg _)) (min_le_left _ _)
    _ ≤ (1 - t) ^ a := Real.rpow_le_rpow_of_nonpos (sub_pos.mpr ht1) hab (min_le_right _ _)

variable {r : ℕ}

private theorem integrableOn_ball_rpow (hr : 0 < r) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun z : Fin r → ℂ => (1 - harrisBallNormSq z) ^ s)
      (harrisNegativeBallSet r) := by
  let E := EuclideanSpace ℂ (Fin r)
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let e : (Fin r → ℂ) ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℂ)).symm
  let μ : Measure E := Measure.map e volume
  let : μ.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have he (z : Fin r → ℂ) : ‖e z‖ ^ 2 = harrisBallNormSq z := by
    rw [EuclideanSpace.norm_sq_eq, harrisBallNormSq]
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_norm_sq (z i)).symm
  have hpre : e ⁻¹' Metric.ball (0 : E) 1 = harrisNegativeBallSet r := by
    ext z
    change e z ∈ Metric.ball (0 : E) 1 ↔ harrisBallNormSq z < 1
    rw [Metric.mem_ball, dist_zero_right, ← he]
    constructor <;> intro h <;> nlinarith [norm_nonneg (e z)]
  have hrad : IntegrableOn (fun y : E => (1 - ‖y‖ ^ 2) ^ s) (Metric.ball 0 1) μ := by
    rw [integrableOn_fun_norm_addHaar (f := fun t : ℝ => (1 - t ^ 2) ^ s) μ]
    exact integrableOn_one_sub_sq_rpow (Module.finrank ℝ E - 1) hs
  have hmp : MeasurePreserving e volume μ := ⟨e.continuous.measurable, rfl⟩
  have h := (hmp.integrableOn_comp_preimage e.toHomeomorph.measurableEmbedding).mpr hrad
  rw [hpre] at h
  refine h.congr_fun (fun z _ => ?_) measurableSet_harrisNegativeBallSet
  change (1 - ‖e z‖ ^ 2) ^ s = (1 - harrisBallNormSq z) ^ s
  rw [he]

/-- The power of `1 - |z|²` on the negative-line ball, extended measurably
to the affine space. -/
def ballBoundaryPower (q : ℝ) (z : Fin r → ℂ) : ℝ :=
  Real.exp (Real.log (1 - harrisBallNormSq z) * q)

theorem measurable_ballBoundaryPower (q : ℝ) :
    Measurable (ballBoundaryPower (r := r) q) :=
  Real.continuous_exp.measurable.comp <|
    (Real.measurable_log.comp (measurable_const.sub continuous_harrisBallNormSq.measurable)).mul_const q

theorem ballBoundaryPower_eq_rpow (q : ℝ) {z : Fin r → ℂ} (hz : z ∈ harrisNegativeBallSet r) :
    ballBoundaryPower q z = (1 - harrisBallNormSq z) ^ q := by
  exact (Real.rpow_def_of_pos (sub_pos.mpr hz) q).symm

/-- Powers strictly above the complex dimension are integrable against
the invariant measure on the negative-line ball. -/
theorem integrable_ballBoundaryPower (hr : 0 < r) {q : ℝ} (hq : (r : ℝ) < q) :
    Integrable (ballBoundaryPower (r := r) q) (ballMeasure r) := by
  refine ⟨(measurable_ballBoundaryPower q).aestronglyMeasurable, ?_⟩
  have hn : 0 ≤ᵐ[ballMeasure r] ballBoundaryPower q :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [hasFiniteIntegral_iff_ofReal hn,
    lintegral_ballMeasure (measurable_ballBoundaryPower q).ennreal_ofReal]
  let s := q - (r + 1 : ℝ)
  have hs : -1 < s := by dsimp [s]; linarith
  have hi := integrableOn_ball_rpow hr hs
  have he : ∀ᵐ z ∂volume.restrict (harrisNegativeBallSet r),
      ENNReal.ofReal (ballDensity z) * ENNReal.ofReal (ballBoundaryPower q z) =
        ENNReal.ofReal ((1 - harrisBallNormSq z) ^ s) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_harrisNegativeBallSet] with z hz
    have hgap : 0 < 1 - harrisBallNormSq z := sub_pos.mpr hz
    rw [ballBoundaryPower_eq_rpow q hz, ballDensity,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hgap.le) _)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_add hgap]
    congr 1
    dsimp [s]
    push_cast
    ring
  rw [lintegral_congr_ae he]
  exact lt_of_le_of_lt (lintegral_ofReal_le_lintegral_enorm _)
    (hasFiniteIntegral_iff_enorm.mp hi.hasFiniteIntegral)

end Langlands.Shimura
