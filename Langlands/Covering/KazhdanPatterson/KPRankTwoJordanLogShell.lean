import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedLimit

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
variable (F : Type) [Field F] [NumberField F]
local notation "I" => normOneIdeles F
local notation "v" => IdeleAbsoluteValue.full F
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

private local instance : MeasurableSpace (Multiplicative ℝ) := inferInstanceAs (MeasurableSpace ℝ)
private local instance : BorelSpace (Multiplicative ℝ) := inferInstanceAs (BorelSpace ℝ)

theorem splitLog_normOne (u : I) : splitLog F u.val = 0 := by
  rw [splitLog,show v u.val = 1 from u.property,Units.val_one,NNReal.coe_one,Real.log_one]

/-- Logarithmic coordinates on the full idèle group. -/
def jordanLogChart : (Multiplicative ℝ) × (↥I) ≃ₜ* Ideles F where
  toFun p := splitIdele F p.1.toAdd * p.2.val
  invFun t := (Multiplicative.ofAdd (splitLog F t),⟨splitIdele F (-(splitLog F t)) * t,by
    apply Units.ext
    apply NNReal.eq
    change ((v (splitIdele F (-(splitLog F t)) * t) : ℝ≥0) : ℝ) = 1
    rw [← Real.exp_log (IdeleAbsoluteValue.full_pos F _)]
    change Real.exp (splitLog F _) = 1
    rw [splitLog_mul,splitLog_splitIdele,neg_add_cancel,Real.exp_zero]⟩)
  left_inv p := by
    simp only [splitLog_mul,splitLog_splitIdele,splitLog_normOne,add_zero,
      splitIdele_neg,inv_mul_cancel_left]
    rfl
  right_inv t := by
    change splitIdele F (splitLog F t) * (splitIdele F (-(splitLog F t)) * t) = t
    rw [splitIdele_neg]
    exact mul_inv_cancel_left (splitIdele F (splitLog F t)) t
  map_mul' p q := by
    change splitIdele F (p.1.toAdd + q.1.toAdd) * (p.2.val * q.2.val) = _
    rw [splitIdele_add,mul_mul_mul_comm]
  continuous_toFun := ((continuous_splitIdele F).comp
    (show Continuous (fun p : (Multiplicative ℝ) × (↥I) => p.1.toAdd) from continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    apply Continuous.prodMk
    · exact continuous_splitLog F
    · apply Continuous.subtype_mk
      exact ((continuous_splitIdele F).comp (continuous_splitLog F).neg).mul continuous_id

variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ]
    (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]

/-- One Haar scalar gives the weighted disintegration for all tests and log translates. -/
theorem exists_jordanIdeleMeasure_logIntegral : ∃ c : ℝ≥0, 0 < c ∧
    ∀ (g : Ideles F → ℂ), Integrable g (jordanIdeleMeasure F μ) → ∀ a : ℝ,
      (∫ t, g t ∂jordanIdeleMeasure F μ) = (c : ℂ) * ∫ s : ℝ,
        ((v (splitIdele F (s-a)) : ℝ≥0) : ℝ) • ∫ u : I, g (splitIdele F (s-a) * u.val) ∂ν := by
  let vol₀ : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let : IsHaarMeasure vol₀ := {
    toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
    map_mul_left_eq_self x := map_add_left_eq_self (volume : Measure ℝ) x.toAdd
    toIsOpenPosMeasure := inferInstanceAs (IsOpenPosMeasure (volume : Measure ℝ)) }
  let p : ℝ × (↥I) → Ideles F := fun x => splitIdele F x.1 * x.2.val
  let ρ := (volume : Measure ℝ).prod ν
  have hm : Measurable p := (jordanLogChart F).continuous.measurable
  have : IsHaarMeasure (ρ.map p) := (jordanLogChart F).isHaarMeasure_map (vol₀.prod ν)
  let c := haarScalarFactor μ (ρ.map p)
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨c,hc,fun g hi a => ?_⟩
  let V : Ideles F → ℝ≥0 := fun t => v t
  have hV : Measurable V := (Units.continuous_val.comp (v).continuous).measurable
  have he : μ = c • ρ.map p := isMulLeftInvariant_eq_smul μ _
  rw [jordanIdeleMeasure,integrable_withDensity_iff_integrable_smul hV,he] at hi
  have hi' := hi.smul_measure_nnreal (c := c⁻¹)
  rw [smul_smul,inv_mul_cancel₀ hc.ne',one_smul] at hi'
  have hi'' : Integrable (fun x => V (p x) • g (p x)) ((volume : Measure ℝ).prod ν) :=
    hi'.comp_measurable hm
  rw [jordanIdeleMeasure,integral_withDensity_eq_integral_smul hV,he,
    integral_smul_nnreal_measure,integral_map hm.aemeasurable hi'.aestronglyMeasurable,
    integral_prod _ hi'',NNReal.smul_def,Complex.real_smul]
  congr 1
  rw [← integral_sub_right_eq_self _ a]
  apply integral_congr_ae
  filter_upwards with s
  simp only [p,V,map_mul,show ∀ u : I, v u.val = 1 from fun u => u.property,
    mul_one,NNReal.smul_def,integral_smul]

variable {X : Type} (χ : Ideles F →* ℂ)

/-- The oriented part of a logarithmic shell between two shifts. -/
def jordanLogShell (β γ : X → ℝ) (f : Adeles F × X → ℂ) (r : ℝ) (k : X) (s : ℝ) : ℂ :=
  ((if β k ≤ s then (1 : ℂ) else 0) - (if γ k ≤ s then 1 else 0)) *
    jordanTwistedBoundary F ν χ (fun _ => s) f r k

/-- Comparing the cutoffs only uses norm-one averages in the fixed interval
containing the two shifts. -/
theorem exists_jordanLogShell_integral (hs : ∀ s, χ (splitIdele F s) = 1) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (β γ : X → ℝ) (f : Adeles F × X → ℂ) (r : ℝ) (k : X)
      (a b : ℝ), β k ∈ Icc a b → γ k ∈ Icc a b →
      Integrable (fun t => jordanTwistedCutoff F χ β f r (t,k) -
        jordanTwistedCutoff F χ γ f r (t,k)) (jordanIdeleMeasure F μ) →
      (∫ t, jordanTwistedCutoff F χ β f r (t,k) - jordanTwistedCutoff F χ γ f r (t,k)
        ∂jordanIdeleMeasure F μ) =
        (c : ℂ) * ∫ s in Icc a b, jordanLogShell F ν χ β γ f r k s := by
  obtain ⟨c,hc,he⟩ := exists_jordanIdeleMeasure_logIntegral F μ ν
  refine ⟨c,hc,fun β γ f r k a b hβ hγ hi => ?_⟩
  have hz : ∀ s, s ∉ Icc a b → jordanLogShell F ν χ β γ f r k s = 0 := by
    intro s h
    rcases lt_or_ge s a with h₁ | h₁
    · simp [jordanLogShell,not_le.mpr (h₁.trans_le hβ.1),not_le.mpr (h₁.trans_le hγ.1)]
    · have hb : b ≤ s := le_of_not_ge fun h₂ => h ⟨h₁,h₂⟩
      simp [jordanLogShell,hβ.2.trans hb,hγ.2.trans hb]
  rw [he _ hi (2*r),setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  apply congrArg ((c : ℂ) * ·)
  apply integral_congr_ae
  filter_upwards with s
  simp only [jordanTwistedCutoff,jordanArchCutoff,splitLog_mul,splitLog_splitIdele,
    splitLog_normOne,add_zero,sub_le_sub_iff_right,map_mul,hs,one_mul,Units.val_mul,
    jordanLogShell,jordanTwistedBoundary,jordanTwistedAverage,jordanNormOneValue,smul_eq_mul]
  by_cases h₁ : β k ≤ s <;> by_cases h₂ : γ k ≤ s <;> simp [h₁,h₂,integral_neg]

end Langlands.KazhdanPatterson.RankTwoMoments
