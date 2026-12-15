import Langlands.Covering.KazhdanPatterson.KPRankTwoSeriesTail
import Langlands.Global.AdelicInducedInnerProduct

noncomputable section
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global.AdelicGroupPoints
local notation "X₁" => (Fin 1 → ℝ)
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)
variable {Q J : Type*} [MeasurableSpace Q] {μ : Measure Q} [SFinite μ]
  {p : J → Q × (Fin 1 → ℝ) → ℂ} {g : J → ℝ → ℂ} {c : ℂ}

/-- Quotient integrals at a constant spectral coordinate, with a fixed change of Haar measure. -/
def LineIntegral (μ : Measure Q) (p : J → Q × X₁ → ℂ) (g : J → ℝ → ℂ) (c : ℂ) : Prop :=
  ∀ j t, g j t = c * ∫ q, p j (q, fun _ => t) ∂μ

private theorem line_measure : ω = ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume : Measure X₁) := by
  unfold spectralMeasure
  rw [smul_smul, pow_one]
  conv_rhs =>
    rw [ENNReal.ofReal_inv_of_pos (by positivity),
      show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top)]
  norm_num

private theorem integrate_line (f : X₁ → ℂ) :
    (∫ t : ℝ, f (fun _ => t)) = (4 * Real.pi : ℂ) * ∫ x, f x ∂ω := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).symm.integral_comp' f
  change (∫ t : ℝ, f (fun _ => t)) = ∫ x, f x at h
  rw [h, line_measure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul,
    ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_inv_cancel₀ (by exact_mod_cast (by positivity : (4 : ℝ) * Real.pi ≠ 0)), one_mul]

omit [SFinite μ] in
theorem LineIntegral.series (h : LineIntegral μ p g c) :
    (∑' j, ∫ t, g j t) = c * (4 * Real.pi : ℂ) * cutoffSeries μ ω p := by
  unfold cutoffSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp_rw [h j, integral_const_mul]
  rw [integrate_line (fun x => ∫ q, p j (q,x) ∂μ), ← mul_assoc]

theorem LineIntegral.integrable (h : LineIntegral μ p g c) (hp : SeriesIntegrable (μ.prod ω) p) :
    SeriesIntegrable volume g := by
  let : SFinite ω := by rw [line_measure]; infer_instance
  let f := fun j x => ∫ q, p j (q,x) ∂μ
  have hi (j) : Integrable (f j) volume := by
    have hf : Integrable (f j) ω := (hp.2 j).integral_prod_right
    rw [line_measure, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hf
    exact hf
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm
  refine ⟨?_, fun j => ?_⟩
  · have hf : (∑' j, ∫⁻ x, ‖f j x‖ₑ ∂ω) < ⊤ := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) hp.1
      rw [lintegral_prod_symm _ (hp.2 j).aemeasurable.enorm]
      exact lintegral_mono fun _ => enorm_integral_le_lintegral_enorm _
    simp only [line_measure, lintegral_smul_measure, smul_eq_mul, ENNReal.tsum_mul_left] at hf
    have hfin : (∑' j, ∫⁻ x, ‖f j x‖ₑ) < ⊤ := by
      by_contra! hh
      rw [top_le_iff.mp hh, ENNReal.mul_top (by positivity)] at hf
      exact lt_irrefl _ hf
    have heq (j) : (∫⁻ t, ‖g j t‖ₑ) = ‖c‖ₑ * ∫⁻ x, ‖f j x‖ₑ := by
      simp_rw [h j, enorm_mul]
      rw [lintegral_const_mul' _ _ enorm_ne_top]
      exact congrArg (‖c‖ₑ * ·) (he.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
        (fun x => ‖f j x‖ₑ))
    simp_rw [heq, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top enorm_lt_top hfin
  · rw [show g j = (fun t => c * f j (fun _ => t)) from funext (h j)]
    exact (he.integrable_comp_of_integrable (hi j)).const_mul c

end Langlands.KazhdanPatterson.RankTwoMoments
