import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchHaar
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanIdeleOrbit
import Langlands.Analysis.CompactKernelHaarLpProof
import Mathlib.Topology.Algebra.Group.OpenMapping

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.NormOneIdeleClass Langlands.Global.AdelicGroupPoints
open Filter Set
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "L" => InfiniteCompletion F w
local notation "v" => IdeleAbsoluteValue.full F
local notation "j" => infiniteIdeleInclusion F w
local notation "I" => normOneIdeles F
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : MeasurableSpace (InfiniteCompletion F w)ˣ := borel _
private local instance : BorelSpace (InfiniteCompletion F w)ˣ := ⟨rfl⟩
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩
private local instance : T2Space (Adeles F) := adeles_t2Space F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : LocallyCompactSpace (Ideles F) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology (Ideles F) := by
  have : SecondCountableTopology (Adeles F)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology (↥(normOneIdeles F)) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : LocallyCompactSpace (↥(normOneIdeles F)) :=
  (show IsClosed (I : Set (Ideles F)) from isClosed_singleton.preimage (v).continuous).locallyCompactSpace
private local instance : LocallyCompactSpace (InfiniteCompletion F w)ˣ :=
  IsOpenUnits.isOpenEmbedding_unitsVal.locallyCompactSpace
private local instance : SecondCountableTopology (InfiniteCompletion F w)ˣ := by
  have := infiniteCompletion_secondCountableTopology F w
  exact Units.isEmbedding_val₀.secondCountableTopology

/-- Multiplication by a single-place idèle on the norm-one subgroup. -/
def jordanArchProduct : (↥I) × Lˣ →ₜ* Ideles F where
  toFun p := p.1.val * j p.2
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul,Prod.snd_mul,Subgroup.coe_mul,map_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    ((j).continuous.comp continuous_snd)
local notation "q₀" => jordanArchProduct F w

theorem full_jordanArchProduct (p : (↥I) × Lˣ) : v (q₀ p) = v (j p.2) := by
  change v (p.1.val * j p.2) = _
  rw [map_mul,show v p.1.val = 1 from p.1.property,one_mul]

theorem surjective_jordanArchProduct : Function.Surjective (q₀) := by
  intro t
  let r := Real.exp (splitLog F t / w.mult)
  let z : Lˣ := Units.map (PositiveRealIdeles.realEmbedding F w).toMonoidHom
    (Units.mk0 r (Real.exp_pos _).ne')
  have hz : v (j z) = v t := by
    apply Units.ext
    apply NNReal.eq
    rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion]
    change ‖PositiveRealIdeles.realEmbedding F w r‖ ^ w.mult = _
    rw [PositiveRealIdeles.norm_realEmbedding,abs_of_pos (Real.exp_pos _),← Real.exp_nat_mul,
      mul_div_cancel₀ _ NumberField.InfinitePlace.mult_coe_ne_zero]
    exact Real.exp_log (IdeleAbsoluteValue.full_pos F t)
  have hu : t * (j z)⁻¹ ∈ I := by
    change v (t * (j z)⁻¹) = 1
    rw [map_mul,map_inv,hz,mul_inv_cancel]
  exact ⟨(⟨_,hu⟩,z),inv_mul_cancel_right _ _⟩

theorem isCompact_ker_jordanArchProduct : IsCompact ((q₀).ker : Set ((↥I) × Lˣ)) := by
  let S : Set Lˣ := {z | ‖z.val‖ = 1}
  have hs : IsCompact S := by
    apply Units.isEmbedding_val₀.isCompact_iff.mpr
    have he : Units.val '' S = Metric.sphere (0 : L) 1 := by
      ext x
      rw [Metric.mem_sphere,dist_zero_right]
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ha
      · intro hx
        have nz : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ zero_lt_one)
        exact ⟨Units.mk0 x nz,hx,rfl⟩
    rw [he]
    exact (isCompact_closedBall_infiniteCompletion F w 1).of_isClosed_subset
      Metric.isClosed_sphere Metric.sphere_subset_closedBall
  have hI : IsClosed (I : Set (Ideles F)) := isClosed_singleton.preimage (v).continuous
  have hC := hI.isClosedEmbedding_subtypeVal.isCompact_preimage (hs.image (j).continuous.inv)
  refine (hC.prod hs).of_isClosed_subset (isClosed_singleton.preimage (q₀).continuous) ?_
  intro p hp
  change q₀ p = 1 at hp
  have hz : p.2 ∈ S := by
    have h : ((v (j p.2) : ℝ≥0) : ℝ) = 1 := by
      rw [← full_jordanArchProduct F w p,hp,map_one]
      rfl
    rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) NumberField.InfinitePlace.mult_ne_zero).mp h
  exact ⟨⟨p.2,hz,(eq_inv_of_mul_eq_one_left hp).symm⟩,hz⟩

variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ]
    (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
    (σ : Measure (InfiniteCompletion F w)) [IsAddHaarMeasure σ]
local notation "η" => jordanArchHaar F w σ
local notation "τ" => σ.comap (Units.val : Lˣ → L)

theorem isHaarMeasure_map_jordanArchProduct : IsHaarMeasure ((ν.prod (η)).map (q₀)) := by
  have := isHaarMeasure_jordanArchHaar F w σ
  have hs := surjective_jordanArchProduct F w
  have ho := (q₀).toMonoidHom.isOpenMap_of_sigmaCompact hs (q₀).continuous
  have hq := Langlands.compactKernelProperMap _ _ (q₀) hs ho (isCompact_ker_jordanArchProduct F w)
  exact Measure.isHaarMeasure_map (ν.prod (η)) (q₀).toMonoidHom (q₀).continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hq).2

/-- Product description of the weighted measure at an arbitrary translating idèle.
The same positive scalar works at every translate. -/
theorem exists_jordanIdeleMeasure_archProduct : ∃ c : ℝ≥0, 0 < c ∧ ∀ t : Ideles F,
    jordanIdeleMeasure F μ = (c * (v t : ℝ≥0)) •
      (ν.prod (τ)).map (fun p => t * q₀ p) := by
  have := isHaarMeasure_jordanArchHaar F w σ
  have := isHaarMeasure_map_jordanArchProduct F w ν σ
  let c := haarScalarFactor μ ((ν.prod (η)).map (q₀))
  refine ⟨c,haarScalarFactor_pos_of_isHaarMeasure _ _,fun t => ?_⟩
  let p : (↥I) × Lˣ → Ideles F := fun x => t * q₀ x
  have hp : Measurable p := (continuous_const.mul (q₀).continuous).measurable
  have hu : μ = c • (ν.prod (η)).map p := by
    change μ = c • (ν.prod (η)).map ((t * ·) ∘ (q₀))
    rw [← Measure.map_map (continuous_const_mul t).measurable
      (show Measurable (q₀) from (q₀).continuous.measurable),
      map_mul_left_eq_self]
    exact isMulLeftInvariant_eq_smul μ _
  let V : Ideles F → ℝ≥0∞ := fun t => (v t : ℝ≥0)
  have hV : Measurable V := (ENNReal.continuous_coe.comp (Units.continuous_val.comp
    (v).continuous)).measurable
  let W : Lˣ → ℝ≥0∞ := fun z => V (j z)
  have hW : Measurable W := hV.comp (j).continuous.measurable
  have hw : (fun x => V (p x)) = V t • (fun x : (↥I) × Lˣ => W x.2) := by
    funext x
    simp only [W,p,V,map_mul,Units.val_mul,ENNReal.coe_mul,full_jordanArchProduct,
      Pi.smul_apply,smul_eq_mul]
  change μ.withDensity V = (c * (v t : ℝ≥0)) • (ν.prod (τ)).map p
  rw [hu,← Measure.coe_nnreal_smul,withDensity_smul_measure,jordan_withDensity_map _ hp hV,
    hw,withDensity_smul _ (show Measurable (fun x : (↥I) × Lˣ => W x.2) from hW.comp measurable_snd),
    Measure.map_smul _ hp.aemeasurable,← prod_withDensity_right hW]
  change (c : ℝ≥0∞) • V t • (ν.prod ((η).withDensity (fun z => ((v (j z) : ℝ≥0) : ℝ≥0∞)))).map p = _
  rw [jordanArchHaar_weight, mul_smul]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
