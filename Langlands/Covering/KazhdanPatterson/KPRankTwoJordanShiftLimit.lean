import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedIntegrable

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
local notation "A" => Adeles F
private local instance : SecondCountableTopology (↥(normOneIdeles F)) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance : LocallyCompactSpace (↥(normOneIdeles F)) :=
  (show IsClosed (I : Set (Ideles F)) from isClosed_singleton.preimage (v).continuous).locallyCompactSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {χ : Ideles F →* ℂ} {β γ : X → ℝ} {f : Adeles F × X → ℂ}
    (hχ : Continuous χ) (hn : ∀ t, ‖χ t‖ = 1) (hp : ∀ a, χ (diagonalUnits F a) = 1)
    (hχ₁ : ∃ u : (↥(normOneIdeles F)), χ u.val ≠ 1) (hs : ∀ s, χ (splitIdele F s) = 1)

include hχ hn hp hχ₁ in
private theorem eventually_logShell_le (ν : Measure (↥I)) [IsHaarMeasure ν]
    {C : Set (↥I)} (hC : IsFundamentalDomain (normOnePrincipal F) C ν) (hν : ν C = 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r in atTop, ∀ (k : X) (s : ℝ), s ∈ Icc a b → ‖jordanLogShell F ν χ β γ f r k s‖ ≤ δ := by
  obtain ⟨ρ,D,h₀,hD,hρ⟩ := exists_jordanAdeleHaar F
  let Y := (↥(Icc a b)) × X
  let g : A × Y → ℂ := fun p => f (p.1,p.2.2)
  let q : Y → ℝ := fun x => x.1.val
  have hq : Continuous q := continuous_subtype_val.comp continuous_fst
  have hg : Continuous g := hf.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hg' : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((hc.image continuous_fst).prod (isCompact_univ (X := Y)))
    exact fun p h => ⟨⟨(p.1,p.2.2),subset_tsupport f h,rfl⟩,mem_univ _⟩
  have ht := tendstoUniformly_jordanTwistedBoundary F ν χ hχ hn hp hχ₁ ρ hC hν hD hρ hq hg hg'
  filter_upwards [Metric.tendstoUniformly_iff.mp ht δ hδ] with r hr k s h
  have hd : dist 0 (jordanTwistedBoundary F ν χ (fun _ => s) f r k) < δ := hr (⟨s,h⟩,k)
  rw [dist_zero_left] at hd
  by_cases h₁ : β k ≤ s <;> by_cases h₂ : γ k ≤ s <;>
    simp [jordanLogShell,h₁,h₂,hδ.le,hd.le]

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ] (κ : Measure X) [IsFiniteMeasure κ]
local notation "M" => jordanIdeleMeasure F μ

include hχ hn hp hχ₁ hs in
/-- Changing the height shift has vanishing effect for a nontrivial norm-one twist. -/
theorem tendsto_jordanTwistedIntegral_sub (hβ : Continuous β) (hγ : Continuous γ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun r => jordanTwistedIntegral F μ κ χ β f r - jordanTwistedIntegral F μ κ χ γ f r)
      atTop (𝓝 0) := by
  obtain ⟨ν,C,h₀,hC,hν⟩ := exists_jordanNormOneHaar F
  obtain ⟨c,_,he⟩ := exists_jordanLogShell_integral F (X := X) μ ν χ hs
  have : SFinite (M) := by unfold jordanIdeleMeasure; infer_instance
  have hR := (isCompact_range hβ).union (isCompact_range hγ)
  obtain ⟨a,ha⟩ := hR.bddBelow
  obtain ⟨b,hb⟩ := hR.bddAbove
  have h₁ (k : X) : β k ∈ Icc a b :=
    ⟨ha (Or.inl (mem_range_self k)),hb (Or.inl (mem_range_self k))⟩
  have h₂ (k : X) : γ k ∈ Icc a b :=
    ⟨ha (Or.inr (mem_range_self k)),hb (Or.inr (mem_range_self k))⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hδε⟩ := exists_pos_mul_lt hε (‖(c : ℂ)‖ * volume.real (Icc a b) * κ.real univ)
  filter_upwards [eventually_logShell_le F (β := β) (γ := γ) hχ hn hp hχ₁ ν hC hν hf hc a b hδ]
    with r hr
  have hi := integrable_jordanTwistedCutoff F μ κ hχ hβ hf hc r
  have hj := integrable_jordanTwistedCutoff F μ κ hχ hγ hf hc r
  have hd : Integrable (fun p => jordanTwistedCutoff F χ β f r p - jordanTwistedCutoff F χ γ f r p)
      ((M).prod κ) := hi.sub hj
  rw [dist_zero_right,jordanTwistedIntegral,jordanTwistedIntegral,← integral_sub hi hj,
    integral_prod_symm _ hd]
  have hbound : ‖(c : ℂ)‖ * (δ * volume.real (Icc a b)) * κ.real univ < ε := by
    convert hδε using 1
    ring
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const ?_) hbound
  filter_upwards [hd.prod_left_ae] with k hk
  rw [he β γ f r k a b (h₁ k) (h₂ k) hk,norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    isCompact_Icc.measure_lt_top (hr k)) (norm_nonneg _)

/-- Mellin integral with the lower cutoff on the idèle norm. -/
def jordanTwistedMellin (χ : Ideles F →* ℂ) (g : A → ℂ) (r : ℝ) : ℂ :=
  ∫ t, if -(2*r) ≤ splitLog F t then χ t * g t.val else 0 ∂(M)

include hχ in
theorem jordanTwistedIntegral_zero (hf : Continuous f) (hc : HasCompactSupport f) (r : ℝ) :
    jordanTwistedIntegral F μ κ χ (fun _ => 0) f r =
      jordanTwistedMellin F μ χ (fun x => ∫ k, f (x,k) ∂κ) r := by
  have : SFinite (M) := by unfold jordanIdeleMeasure; infer_instance
  have hi := integrable_jordanTwistedCutoff F μ κ hχ (continuous_const (y := 0)) hf hc r
  rw [jordanTwistedIntegral,integral_prod _ hi,jordanTwistedMellin]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : -(2*r) ≤ splitLog F t <;>
    simp [jordanTwistedCutoff,jordanArchCutoff,h,integral_const_mul]

include hχ hn hp hχ₁ hs in
/-- The unshifted Mellin integral of the compact average represents the shifted
term up to an error tending to zero. -/
theorem tendsto_jordanTwistedIntegral_sub_mellin (hβ : Continuous β)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun r => jordanTwistedIntegral F μ κ χ β f r -
      jordanTwistedMellin F μ χ (fun x => ∫ k, f (x,k) ∂κ) r) atTop (𝓝 0) := by
  simpa only [jordanTwistedIntegral_zero F hχ μ κ hf hc] using
    tendsto_jordanTwistedIntegral_sub F hχ hn hp hχ₁ hs μ κ hβ (continuous_const (y := 0)) hf hc

end Langlands.KazhdanPatterson.RankTwoMoments
