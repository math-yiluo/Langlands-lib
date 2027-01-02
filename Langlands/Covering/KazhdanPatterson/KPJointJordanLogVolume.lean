import Langlands.Covering.KazhdanPatterson.KPJointJordanAnnulus
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchProduct

/-! # The logarithmic image of the local Jordan measure -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Set Metric
open scoped NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "L" => InfiniteCompletion F w
local notation "B" => ball (0 : L) 1
local notation "j" => infiniteIdeleInclusion F w
local notation "v" => IdeleAbsoluteValue.full F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : MeasurableSpace (InfiniteCompletion F w)ˣ := borel _
private local instance : BorelSpace (InfiniteCompletion F w)ˣ := ⟨rfl⟩
private local instance : ProperSpace (InfiniteCompletion F w) := by
  let : NontriviallyNormedField (InfiniteCompletion F w) :=
    Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
  exact ProperSpace.of_locallyCompactSpace (InfiniteCompletion F w)

/-- The normalized logarithmic coordinate on the local multiplicative group. -/
def jordanUnitLog (z : Lˣ) : ℝ := splitLog F (j z)
local notation "ℓ" => jordanUnitLog F w

theorem continuous_jordanUnitLog : Continuous (ℓ) := (continuous_splitLog F).comp (j).continuous

theorem jordanUnitLog_eq (z : Lˣ) : ℓ z = w.mult * Real.log ‖z.val‖ := by
  change Real.log ((v (j z) : ℝ≥0) : ℝ) = _
  rw [← jordanLocalLog_unit,jordanLocalLog,Real.log_pow]

theorem surjective_jordanUnitLog : Function.Surjective (ℓ) := by
  intro b
  obtain ⟨p,hp⟩ := surjective_jordanArchProduct F w (splitIdele F b)
  refine ⟨p.2,?_⟩
  change Real.log ((v (j p.2) : ℝ≥0) : ℝ) = _
  rw [← full_jordanArchProduct F w p,hp]
  exact splitLog_splitIdele F b

variable (σ : Measure (InfiniteCompletion F w)) [σ.IsAddHaarMeasure]
local notation "η" => jordanArchHaar F w σ

private theorem jordanArchHaar_annulus {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (η).real (Units.val ⁻¹' (B ∩ {x : L | r < ‖x‖})) =
      σ.real (B) * (-Real.log (r ^ w.mult)) := by
  let := InfinitePlaceGroupPoints.completionRCLike F w
  let S := {x : L | r < ‖x‖}
  have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  have he : MeasurableEmbedding (Units.val : Lˣ → L) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  have hs : B ∩ S ⊆ range (Units.val : Lˣ → L) := by
    intro x hx
    exact ⟨Units.mk0 x (norm_pos_iff.mp (hr.trans hx.2)),rfl⟩
  let d := fun z : Lˣ => (v (j z⁻¹) : ℝ≥0)
  have hd : Measurable d := (Units.continuous_val.comp
    ((v).continuous.comp ((j).continuous.comp continuous_inv))).measurable
  have h := integral_inv_dim_ball σ hr hr'
  rw [InfiniteAdelicGroupPoints.finrank_completion F w] at h
  let g := fun x : L => (‖x‖ ^ w.mult)⁻¹
  change (∫ x in B, S.indicator g x ∂σ) = _ at h
  rw [setIntegral_indicator hS] at h
  have hg : (∫ x in B ∩ S, g x ∂σ) = ∫ z in Units.val ⁻¹' (B ∩ S), g z.val
      ∂σ.comap (Units.val : Lˣ → L) := by
    rw [← he.setIntegral_map,he.map_comap,Measure.restrict_restrict_of_subset hs]
  have h1 := setIntegral_const (μ := η) (s := Units.val ⁻¹' (B ∩ S)) (1 : ℝ)
  rw [smul_eq_mul,mul_one,jordanArchHaar,setIntegral_withDensity_eq_setIntegral_smul hd _
    (he.measurable (measurableSet_ball.inter hS))] at h1
  rw [jordanArchHaar,← h1,← h,hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change (v (j z⁻¹) : ℝ≥0) • (1 : ℝ) = (‖z.val‖ ^ w.mult)⁻¹
  rw [map_inv,map_inv,Units.val_inv_eq_inv_val,jordanArchNorm,NNReal.smul_def,
    smul_eq_mul,mul_one,NNReal.coe_inv,NNReal.coe_pow,coe_nnnorm]

theorem jordanArchHaar_preimage_Ioo_zero {a : ℝ} (ha : a < 0) :
    η ((ℓ) ⁻¹' Ioo a 0) = σ (B) * ENNReal.ofReal (-a) := by
  let r := Real.exp (a / w.mult)
  have hd : 0 < (w.mult : ℝ) := Nat.cast_pos.mpr NumberField.InfinitePlace.mult_pos
  have hsub : (ℓ) ⁻¹' Ioo a 0 = Units.val ⁻¹' (B ∩ {x : L | r < ‖x‖}) := by
    ext z
    have hz := norm_pos_iff.mpr z.ne_zero
    simp only [mem_preimage,mem_Ioo,jordanUnitLog_eq,mem_inter_iff,mem_ball,dist_zero_right,
      mem_ofPred_eq,r,← Real.lt_log_iff_exp_lt hz,div_lt_iff₀' hd]
    rw [← Real.log_neg_iff hz,and_comm]
    exact and_congr (by simpa using (mul_lt_mul_iff_right₀ hd (b := Real.log ‖z.val‖) (c := 0))) Iff.rfl
  have h := jordanArchHaar_annulus F w σ (Real.exp_pos (a / w.mult))
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg ha.le hd.le))
  rw [Real.log_pow,Real.log_exp,mul_div_cancel₀ _ hd.ne',measureReal_def,measureReal_def] at h
  have hp := ENNReal.toReal_pos (measure_ball_pos σ (0 : L) one_pos).ne' measure_ball_ne_top
  rw [hsub]
  have hfin : η (Units.val ⁻¹' (B ∩ {x : L | r < ‖x‖})) ≠ ∞ := by
    intro he
    have : 0 < (η (Units.val ⁻¹' (B ∩ {x : L | r < ‖x‖}))).toReal := h.symm ▸ mul_pos hp (neg_pos.mpr ha)
    rw [he,ENNReal.toReal_top] at this
    exact lt_irrefl _ this
  rw [← ENNReal.ofReal_toReal hfin]
  unfold r
  rw [h,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_toReal measure_ball_ne_top]

/-- The multiplicity in the normalized logarithm cancels the real dimension
in the radial Haar integral. -/
theorem map_jordanUnitLog : (η).map (ℓ) = σ (B) • (volume : Measure ℝ) := by
  have := isHaarMeasure_jordanArchHaar F w σ
  have := (volume : Measure ℝ).isLocallyFiniteMeasure_smul (show σ (B) ≠ ∞ from measure_ball_ne_top)
  symm
  apply Real.measure_ext_Ioo_rat
  intro a b
  rw [Measure.smul_apply,smul_eq_mul,Real.volume_Ioo,Measure.map_apply
    (continuous_jordanUnitLog F w).measurable measurableSet_Ioo]
  obtain ⟨z,hz⟩ := surjective_jordanUnitLog F w b
  have he : (z * ·) ⁻¹' ((ℓ) ⁻¹' Ioo (a : ℝ) b) = (ℓ) ⁻¹' Ioo ((a : ℝ) - b) 0 := by
    ext y
    have hy : ℓ (z * y) = (b : ℝ) + ℓ y := by
      rw [← hz,jordanUnitLog,map_mul,splitLog_mul]; rfl
    simp only [mem_preimage,mem_Ioo,hy,sub_lt_iff_lt_add',add_lt_iff_neg_left]
  rw [← measure_preimage_mul (η) z,he]
  by_cases h : (a : ℝ) - b < 0
  · rw [jordanArchHaar_preimage_Ioo_zero F w σ h,neg_sub]
  · rw [Ioo_eq_empty_of_le (le_of_not_gt h),preimage_empty,measure_empty,
      ENNReal.ofReal_of_nonpos (by linarith),mul_zero]

/-- The unit interval in the degree `-log / 2` has twice the ball mass. -/
theorem jordanArchHaar_degree_interval :
    η ((ℓ) ⁻¹' Ico (-2) 0) = 2 * σ (B) := by
  rw [← Measure.map_apply (continuous_jordanUnitLog F w).measurable measurableSet_Ico,
    map_jordanUnitLog,Measure.smul_apply,smul_eq_mul,Real.volume_Ico,mul_comm]
  norm_num

end Langlands.KazhdanPatterson.RankTwoMoments
