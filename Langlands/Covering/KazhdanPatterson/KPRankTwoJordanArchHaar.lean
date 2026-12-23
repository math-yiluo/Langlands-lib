import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchCancellation
import Langlands.Global.LocalModularCharacter.HaarScaleNorm

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical

theorem jordan_withDensity_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {p : X → Y} (hp : Measurable p) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.map p).withDensity f = (μ.withDensity (fun x => f (p x))).map p := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hg,lintegral_map (hf.mul hg) hp,
    lintegral_map hg hp]
  exact (lintegral_withDensity_eq_lintegral_mul μ (hf.comp hp) (hg.comp hp)).symm

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "L" => InfiniteCompletion F w
local notation "v" => IdeleAbsoluteValue.full F
local notation "j" => infiniteIdeleInclusion F w
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : MeasurableSpace (InfiniteCompletion F w)ˣ := borel _
private local instance : BorelSpace (InfiniteCompletion F w)ˣ := ⟨rfl⟩

theorem jordanArchNorm (z : Lˣ) : (v (j z) : ℝ≥0) = ‖z.val‖₊ ^ w.mult := by
  apply NNReal.eq
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, NNReal.coe_pow, coe_nnnorm]

variable (σ : Measure (InfiniteCompletion F w))
local notation "τ" => σ.comap (Units.val : Lˣ → L)

/-- Multiplicative Haar measure at an infinite place, normalized to recover the
chosen additive Haar measure on weighting by the local idèle norm. -/
def jordanArchHaar : Measure Lˣ :=
  (τ).withDensity (fun z => ((v (j z⁻¹) : ℝ≥0) : ℝ≥0∞))

theorem jordanArchHaar_weight :
    (jordanArchHaar F w σ).withDensity (fun z => ((v (j z) : ℝ≥0) : ℝ≥0∞)) = τ := by
  have hc : Continuous (fun z => ((v (j z) : ℝ≥0) : ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp (Units.continuous_val.comp ((v).continuous.comp (j).continuous))
  unfold jordanArchHaar
  have hm : Measurable (fun z => ((v (j z⁻¹) : ℝ≥0) : ℝ≥0∞)) :=
    (hc.comp continuous_inv).measurable
  rw [← withDensity_mul _ hm hc.measurable]
  refine Eq.trans (congrArg (Measure.withDensity (τ)) ?_) withDensity_one
  funext z
  change ((v (j z⁻¹) : ℝ≥0) : ℝ≥0∞) * ((v (j z) : ℝ≥0) : ℝ≥0∞) = 1
  rw [← ENNReal.coe_mul,← Units.val_mul,← map_mul,← map_mul,inv_mul_cancel,map_one,map_one]
  rfl

variable [IsAddHaarMeasure σ]

private theorem map_comap_mul (a : Lˣ) :
    (τ).map (a * ·) = (v (j a⁻¹) : ℝ≥0) • (τ) := by
  have he : MeasurableEmbedding (Units.val : Lˣ → L) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  have hn : (v (j a⁻¹) : ℝ≥0) = (‖a.val‖₊ ^ w.mult)⁻¹ := by
    rw [map_inv,map_inv,Units.val_inv_eq_inv_val,jordanArchNorm]
  ext s hs
  have hi : Units.val '' ((a * ·) ⁻¹' s) = (a.val * ·) ⁻¹' (Units.val '' s) := by
    ext z
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨a*b,hb,rfl⟩
    · rintro ⟨b,hb,hz⟩
      refine ⟨a⁻¹*b,?_,?_⟩
      · simpa using hb
      · rw [Units.val_mul,hz,← mul_assoc,Units.inv_mul,one_mul]
  rw [Measure.map_apply (continuous_const_mul a).measurable hs,he.comap_apply,hi,
    ← Measure.map_apply (continuous_const_mul a.val).measurable (he.measurableSet_image' hs),
    infiniteCompletion_map_mul_left w σ a.ne_zero,hn,Measure.smul_apply,Measure.smul_apply,
    he.comap_apply]

theorem isHaarMeasure_jordanArchHaar : IsHaarMeasure (jordanArchHaar F w σ) := by
  have he : Topology.IsOpenEmbedding (Units.val : Lˣ → L) := IsOpenUnits.isOpenEmbedding_unitsVal
  have : IsOpenPosMeasure (τ) := ⟨fun s hs hne => by
    rw [he.measurableEmbedding.comap_apply]
    exact (he.isOpenMap s hs).measure_ne_zero _ (hne.image _)⟩
  have : IsFiniteMeasureOnCompacts (τ) := ⟨fun s hs => by
    rw [he.measurableEmbedding.comap_apply]
    exact (hs.image he.continuous).measure_lt_top⟩
  let d : Lˣ → ℝ≥0 := fun z => v (j z⁻¹)
  have hd : Continuous d := Units.continuous_val.comp
    ((v).continuous.comp ((j).continuous.comp continuous_inv))
  let D : Lˣ → ℝ≥0∞ := fun z => d z
  have hm : Measurable D := (ENNReal.continuous_coe.comp hd).measurable
  have hn (z : Lˣ) : d z ≠ 0 := (v (j z⁻¹)).ne_zero
  have : IsLocallyFiniteMeasure (jordanArchHaar F w σ) :=
    IsLocallyFiniteMeasure.withDensity_coe hd
  refine { toIsFiniteMeasureOnCompacts := inferInstance
           toIsOpenPosMeasure := (withDensity_absolutelyContinuous' (μ := τ) hm.aemeasurable
             (Eventually.of_forall fun z => ENNReal.coe_ne_zero.mpr (hn z))).isOpenPosMeasure
           map_mul_left_eq_self := fun a => ?_ }
  have hD : (fun z => D (a*z)) = D a • D := by
    funext z
    simp only [Pi.smul_apply,smul_eq_mul,D,d,mul_inv,map_mul,Units.val_mul,ENNReal.coe_mul]
  have ha := (continuous_const_mul a).measurable
  have h := jordan_withDensity_map (τ) ha hm
  rw [map_comap_mul,← Measure.coe_nnreal_smul,withDensity_smul_measure,hD,
    withDensity_smul _ hm,Measure.map_smul _ ha.aemeasurable] at h
  change d a • (jordanArchHaar F w σ) = d a • ((jordanArchHaar F w σ).map (a * ·)) at h
  have h' := congrArg (fun m : Measure Lˣ => (d a)⁻¹ • m) h.symm
  simpa only [← mul_smul,inv_mul_cancel₀ (hn a),one_smul] using h'

end Langlands.KazhdanPatterson.RankTwoMoments
