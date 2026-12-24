import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanLogShell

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
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
open Langlands.Global.RankinSelbergGlobal.AdelicDiagonalUnipotentModulus
open scoped Pointwise
local notation "A" => Adeles F

/-- The idèle norm is bounded above when its adèlic value ranges over a compact set. -/
theorem exists_splitLog_le_of_isCompact {K : Set A} (hK : IsCompact K) :
    ∃ b : ℝ, ∀ t : Ideles F, t.val ∈ K → splitLog F t ≤ b := by
  have : CompactSpace (AdeleQuotient F) := compactSpace_adeleQuotient F
  let ρ : Measure A := addHaar
  obtain ⟨V,hV,h₀⟩ := exists_compact_mem_nhds (0 : A)
  have hp : 0 < (ρ V).toReal := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds ρ h₀).ne'
    hV.measure_lt_top.ne
  refine ⟨Real.log ((ρ (K * V)).toReal / (ρ V).toReal),fun t ht => ?_⟩
  apply Real.log_le_log (IdeleAbsoluteValue.full_pos F _)
  apply (le_div_iff₀ hp).mpr
  have hsub : V ⊆ (ContinuousAddEquiv.mulLeft t) ⁻¹' (K * V) :=
    fun x hx => ⟨t.val,ht,x,hx,rfl⟩
  have he := addEquivAddHaarChar_smul_preimage ρ (X := K * V) (ContinuousAddEquiv.mulLeft t)
  rw [addEquivAddHaarChar_mulLeft_eq_full F,ENNReal.smul_def,smul_eq_mul] at he
  have hle : ((v t : ℝ≥0) : ℝ≥0∞) * ρ V ≤ ρ (K * V) :=
    (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans_eq he
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal] using
    ENNReal.toReal_mono (hK.mul hV).measure_lt_top.ne hle

/-- A lower bound on the norm makes the projection to the adèles proper. -/
theorem isCompact_jordanIdeleSlice {K : Set A} (hK : IsCompact K) (a : ℝ) :
    IsCompact {t : Ideles F | t.val ∈ K ∧ a ≤ splitLog F t} := by
  obtain ⟨b,hb⟩ := exists_splitLog_le_of_isCompact F hK
  let B := Icc a b
  have hB : IsCompact B := isCompact_Icc
  let p : ℝ → A := fun s => (splitIdele F (-s)).val
  have hp : Continuous p := Units.continuous_val.comp ((continuous_splitIdele F).comp continuous_neg)
  let U := jordanNormOneValue F ⁻¹' ((p '' B) * K)
  have hU : IsCompact U := isCompact_preimage_jordanNormOneValue F ((hB.image hp).mul hK)
  let m : ℝ × (↥I) → Ideles F := fun x => splitIdele F x.1 * x.2.val
  have hm : Continuous m := ((continuous_splitIdele F).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  refine ((hB.prod hU).image hm).of_isClosed_subset
    ((hK.isClosed.preimage Units.continuous_val).inter
      (isClosed_le continuous_const (continuous_splitLog F))) ?_
  rintro t ⟨ht,ha⟩
  have htB : splitLog F t ∈ B := ⟨ha,hb t ht⟩
  let u := ((jordanLogChart F).symm t).2
  have hu : u ∈ U := ⟨p (splitLog F t),⟨_,htB,rfl⟩,t.val,ht,rfl⟩
  exact ⟨(splitLog F t,u),⟨htB,hu⟩,(jordanLogChart F).apply_symm_apply t⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ] (κ : Measure X) [IsFiniteMeasure κ]
    {χ : Ideles F →* ℂ} {β : X → ℝ} {f : Adeles F × X → ℂ}

/-- Truncated twisted tests are integrable for every continuous shift. -/
theorem integrable_jordanTwistedCutoff (hχ : Continuous χ) (hβ : Continuous β)
    (hf : Continuous f) (hc : HasCompactSupport f) (r : ℝ) :
    Integrable (jordanTwistedCutoff F χ β f r) ((jordanIdeleMeasure F μ).prod κ) := by
  have : IsLocallyFiniteMeasure (jordanIdeleMeasure F μ) :=
    IsLocallyFiniteMeasure.withDensity_coe (Units.continuous_val.comp (v).continuous)
  let g : Ideles F × X → ℂ := fun p => χ p.1 * f (p.1.val,p.2)
  have hg : Continuous g := (hχ.comp continuous_fst).mul
    (hf.comp ((Units.continuous_val.comp continuous_fst).prodMk continuous_snd))
  obtain ⟨a,ha⟩ := (isCompact_range hβ).bddBelow
  let K := Prod.fst '' tsupport f
  let S := {t : Ideles F | t.val ∈ K ∧ a - 2*r ≤ splitLog F t}
  have hS : IsCompact S := isCompact_jordanIdeleSlice F (hc.image continuous_fst) _
  let T := (S ×ˢ (univ : Set X)) ∩ {p | β p.2 - 2*r ≤ splitLog F p.1}
  have hT : IsCompact T := (hS.prod isCompact_univ).inter_right
    (isClosed_le ((hβ.comp continuous_snd).sub continuous_const) ((continuous_splitLog F).comp continuous_fst))
  have he : jordanTwistedCutoff F χ β f r = T.indicator g := by
    funext p
    by_cases hp : β p.2 - 2*r ≤ splitLog F p.1
    · by_cases h : f (p.1.val,p.2) = 0
      · simp only [jordanTwistedCutoff,jordanArchCutoff,ite_eq_left hp,h,mul_zero,indicator,g]
        simp
      have hmem : p ∈ T := ⟨⟨⟨⟨_,subset_tsupport f h,rfl⟩,
        (sub_le_sub (ha (mem_range_self (f := β) p.2)) le_rfl).trans hp⟩,mem_univ _⟩,hp⟩
      rw [indicator_of_mem hmem,jordanTwistedCutoff,jordanArchCutoff,ite_eq_left hp]
    · rw [indicator_of_notMem (show p ∉ T from fun h => hp h.2),jordanTwistedCutoff,
        jordanArchCutoff,ite_eq_right hp,mul_zero]
  rw [he,integrable_indicator_iff hT.measurableSet]
  exact hg.continuousOn.integrableOn_compact hT

/-- Weighted twisted integral at the finite cutoff parameter `r`. -/
def jordanTwistedIntegral (χ : Ideles F →* ℂ) (β : X → ℝ) (f : Adeles F × X → ℂ) (r : ℝ) : ℂ :=
  ∫ p, jordanTwistedCutoff F χ β f r p ∂(jordanIdeleMeasure F μ).prod κ

end Langlands.KazhdanPatterson.RankTwoMoments
