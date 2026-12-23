import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchProduct
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanIdeleCutoff

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open Langlands.Global Langlands.Global.NormOneIdeleClass Langlands.Global.AdelicGroupPoints
open Filter Set Metric
open scoped _root_.Topology NNReal ENNReal Classical

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "L" => InfiniteCompletion F w
local notation "A" => Adeles F
local notation "v" => IdeleAbsoluteValue.full F
local notation "I" => normOneIdeles F
local notation "Q" => jordanArchProduct F w
local notation "B" => ball (0 : L) 1
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
private local instance : MeasurableSpace (InfiniteCompletion F w)ˣ := borel _
private local instance : BorelSpace (InfiniteCompletion F w)ˣ := ⟨rfl⟩
private local instance : MeasurableSpace (↥(normOneIdeles F)) := borel _
private local instance : BorelSpace (↥(normOneIdeles F)) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles F) := borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩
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

variable {X : Type}

/-- Restrict an adèlic test to idèles and impose the shifted Jordan cutoff. -/
def jordanArchCutoff (β : X → ℝ) (f : A × X → ℂ) (r : ℝ) (p : Ideles F × X) : ℂ :=
  if β p.2 - 2*r ≤ splitLog F p.1 then f (p.1.val,p.2) else 0

theorem jordanArchProduct_threshold (s : ℝ) (u : I) (z : Lˣ) :
    s ≤ splitLog F (splitIdele F s * Q (u,z)) ↔ z.val ∈ Bᶜ := by
  rw [splitLog_mul,splitLog_splitIdele,le_add_iff_nonneg_right,splitLog,
    Real.log_nonneg_iff (IdeleAbsoluteValue.full_pos F _),full_jordanArchProduct,
    IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion,
    one_le_pow_iff_of_nonneg (norm_nonneg _) NumberField.InfinitePlace.mult_ne_zero]
  simp [mem_ball]

variable (σ : Measure (InfiniteCompletion F w))
    {f : Adeles F × X → ℂ}
local notation "τ" => σ.comap (Units.val : Lˣ → L)
local notation "Ψ" => jordanArchPrimitive F w σ

private theorem jordanArchCutoff_inner (h : JordanArchCancellation F w σ f)
    (β : X → ℝ) (r : ℝ) (k : X) (u : I) :
    let t := splitIdele F (β k - 2*r)
    (∫ z, jordanArchCutoff F β f r (t * Q (u,z),k) ∂(τ)) = Ψ f ((t*u.val).val,k) := by
  intro t
  have he : MeasurableEmbedding (Units.val : Lˣ → L) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.measurableEmbedding
  have hsub : Bᶜ ⊆ range (Units.val : Lˣ → L) := by
    intro z hz
    have hz' : 1 ≤ ‖z‖ := by simpa [mem_ball] using hz
    exact ⟨Units.mk0 z (norm_pos_iff.mp (zero_lt_one.trans_le hz')),rfl⟩
  let g := fun z => f (jordanDilation F w z * (t * u.val).val,k)
  have hg : (∫ z in Bᶜ, g z ∂σ) = ∫ z in Units.val ⁻¹' Bᶜ, g z.val ∂(τ) := by
    rw [← he.setIntegral_map,he.map_comap,Measure.restrict_restrict_of_subset hsub]
  rw [jordanArchPrimitive_idele F w σ h]
  refine Eq.trans ?_ hg.symm
  rw [← integral_indicator (he.measurable measurableSet_ball.compl)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hz : (t * Q (u,z)).val = jordanDilation F w z.val * (t * u.val).val := by
    rw [jordanDilation_unit,← Units.val_mul]
    exact congrArg Units.val (by
      change t * (u.val * infiniteIdeleInclusion F w z) = _
      ac_rfl)
  simp only [jordanArchCutoff,indicator,mem_preimage,g,hz]
  exact if_congr (jordanArchProduct_threshold F w (β k - 2*r) u z) rfl rfl

variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ]
    (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
local notation "M" => jordanIdeleMeasure F μ

variable [IsAddHaarMeasure σ]

/-- The idèle integral at any integrable truncation is a boundary mean, with
one common normalization for the family of tests and cutoffs. -/
theorem exists_jordanArchCutoff_boundary : ∃ c : ℝ≥0, 0 < c ∧
    ∀ (β : X → ℝ) (f : A × X → ℂ), JordanArchCancellation F w σ f → ∀ (r : ℝ) (k : X),
      Integrable (fun t => jordanArchCutoff F β f r (t,k)) (M) →
      (∫ t, jordanArchCutoff F β f r (t,k) ∂(M)) =
        (c : ℂ) * jordanBoundaryMean F ν β (Ψ f) r k := by
  obtain ⟨c,hc,he⟩ := exists_jordanIdeleMeasure_archProduct F w μ ν σ
  refine ⟨c,hc,fun β f h r k hi => ?_⟩
  let t := splitIdele F (β k - 2*r)
  let m : (↥I) × Lˣ → Ideles F := fun p => t * Q p
  have hm : Measurable m := (continuous_const.mul (Q).continuous).measurable
  have : SFinite (τ) := by
    have := isHaarMeasure_jordanArchHaar F w σ
    rw [← jordanArchHaar_weight F w σ]
    infer_instance
  rw [he t] at hi ⊢
  have hi' := hi.smul_measure_nnreal (c := (c * (v t : ℝ≥0))⁻¹)
  rw [smul_smul,inv_mul_cancel₀ (mul_ne_zero hc.ne' (v t).ne_zero),one_smul] at hi'
  have hi'' : Integrable (fun p => jordanArchCutoff F β f r (m p,k)) (ν.prod (τ)) :=
    hi'.comp_measurable hm
  rw [integral_smul_nnreal_measure,integral_map hm.aemeasurable hi'.aestronglyMeasurable,
    integral_prod _ hi'']
  simp only [NNReal.smul_def,Complex.real_smul,NNReal.coe_mul,Complex.ofReal_mul,mul_assoc,
    jordanBoundaryMean,jordanNormOneAverage]
  refine congrArg (fun a : ℂ => (c : ℂ) * ((((v t : ℝ≥0) : ℝ) : ℂ) * a)) ?_
  exact integral_congr_ae (Eventually.of_forall (jordanArchCutoff_inner F w σ h β r k))

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

/-- Limiting value of the shifted integral under one-place cancellation. -/
theorem exists_tendsto_jordanArchCutoff (κ : Measure X) [IsFiniteMeasure κ]
    (ρ : Measure A) [IsAddHaarMeasure ρ]
    {C : Set (↥I)} (hC : IsFundamentalDomain (normOnePrincipal F) C ν) (hν : ν C = 1)
    {D : Set A} (hD : IsAddFundamentalDomain (principalAdeles F) D ρ) (hρ : ρ D = 1) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (β : X → ℝ) (f : A × X → ℂ),
      Continuous β → Continuous f → HasCompactSupport f → JordanArchCancellation F w σ f →
      (∀ᶠ r in atTop, Integrable (jordanArchCutoff F β f r) ((M).prod κ)) →
      Tendsto (fun r => ∫ p, jordanArchCutoff F β f r p ∂(M).prod κ) atTop
        (𝓝 ((c : ℂ) * ∫ k, ∫ y, Ψ f (y,k) ∂ρ ∂κ)) := by
  obtain ⟨c,hc,he⟩ := exists_jordanArchCutoff_boundary F w (X := X) σ μ ν
  have : SFinite (M) := by unfold jordanIdeleMeasure; infer_instance
  refine ⟨c,hc,fun β f hβ hf hc' h hi => ?_⟩
  have ht := tendsto_integral_jordanBoundaryMean F ν ρ κ hC hν hD hρ hβ
    (continuous_jordanArchPrimitive F w σ hf hc') (hasCompactSupport_jordanArchPrimitive F w σ hc' h)
  refine (ht.const_mul (c : ℂ)).congr' ?_
  filter_upwards [hi] with r hr
  rw [integral_prod_symm _ hr,← integral_const_mul]
  exact integral_congr_ae (hr.prod_left_ae.mono fun k hk => (he β f h r k hk).symm)

end Langlands.KazhdanPatterson.RankTwoMoments
