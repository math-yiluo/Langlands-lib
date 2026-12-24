import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanTwistedBoundary
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchLimit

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
variable (σ : Measure (InfiniteCompletion F w))
    {f : Adeles F × X → ℂ}
local notation "τ" => σ.comap (Units.val : Lˣ → L)
local notation "Ψ" => jordanArchPrimitive F w σ
variable [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)]
    (μ : Measure (Ideles F)) [IsHaarMeasure μ]
    (ν : Measure (↥(normOneIdeles F))) [IsHaarMeasure ν]
local notation "M" => jordanIdeleMeasure F μ

variable [IsAddHaarMeasure σ]
variable (χ : Ideles F →* ℂ)
    (hs : ∀ s, χ (splitIdele F s) = 1) (hw : ∀ z, χ (infiniteIdeleInclusion F w z) = 1)

open private jordanArchCutoff_inner from Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchLimit

/-- Restriction to a shifted truncation with an idèle character. -/
def jordanTwistedCutoff (β : X → ℝ) (f : A × X → ℂ) (r : ℝ) (p : Ideles F × X) : ℂ :=
  χ p.1 * jordanArchCutoff F β f r p

include hs hw

omit [IsAddHaarMeasure σ] [MeasurableSpace (Ideles F)] [BorelSpace (Ideles F)] in
private theorem twisted_cutoff_inner (h : JordanArchCancellation F w σ f)
    (β : X → ℝ) (r : ℝ) (k : X) (u : I) :
    let t := splitIdele F (β k - 2*r)
    (∫ z, jordanTwistedCutoff F χ β f r (t * Q (u,z),k) ∂(τ)) =
      χ u.val • Ψ f ((t*u.val).val,k) := by
  intro t
  have e (z : Lˣ) : χ (t * Q (u,z)) = χ u.val := by
    change χ (splitIdele F _ * (u.val * infiniteIdeleInclusion F w z)) = _
    rw [map_mul, hs, map_mul, hw, mul_one, one_mul]
  simp only [jordanTwistedCutoff,e,integral_const_mul,smul_eq_mul]
  exact congrArg (χ u.val * ·) (jordanArchCutoff_inner F w σ h β r k u)

/-- Splitting off the archimedean variable leaves the twist on norm-one idèles. -/
theorem exists_jordanTwistedCutoff_boundary : ∃ c : ℝ≥0, 0 < c ∧
    ∀ (β : X → ℝ) (f : A × X → ℂ), JordanArchCancellation F w σ f → ∀ (r : ℝ) (k : X),
      Integrable (fun t => jordanTwistedCutoff F χ β f r (t,k)) (M) →
      (∫ t, jordanTwistedCutoff F χ β f r (t,k) ∂(M)) =
        (c : ℂ) * jordanTwistedBoundary F ν χ β (Ψ f) r k := by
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
  have hi'' : Integrable (fun p => jordanTwistedCutoff F χ β f r (m p,k)) (ν.prod (τ)) :=
    hi'.comp_measurable hm
  rw [integral_smul_nnreal_measure,integral_map hm.aemeasurable hi'.aestronglyMeasurable,
    integral_prod _ hi'']
  simp only [NNReal.smul_def,Complex.real_smul,NNReal.coe_mul,Complex.ofReal_mul,mul_assoc,
    jordanTwistedBoundary,jordanTwistedAverage]
  refine congrArg (fun a : ℂ => (c : ℂ) * ((((v t : ℝ≥0) : ℝ) : ℂ) * a)) ?_
  exact integral_congr_ae (Eventually.of_forall (twisted_cutoff_inner F w σ χ hs hw h β r k))

variable [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

/-- An idèle character nontrivial on the norm-one subgroup kills the boundary term. -/
theorem tendsto_jordanTwistedCutoff (hχ : Continuous χ) (hn : ∀ t, ‖χ t‖ = 1)
    (hp : ∀ a, χ (diagonalUnits F a) = 1) (hχ₁ : ∃ u : (↥I), χ u.val ≠ 1)
    (κ : Measure X) [IsFiniteMeasure κ] (ρ : Measure A) [IsAddHaarMeasure ρ]
    {C : Set (↥I)} (hC : IsFundamentalDomain (normOnePrincipal F) C ν) (hν : ν C = 1)
    {D : Set A} (hD : IsAddFundamentalDomain (principalAdeles F) D ρ) (hρ : ρ D = 1)
    {β : X → ℝ} (hβ : Continuous β) (hf : Continuous f) (hc : HasCompactSupport f)
    (h : JordanArchCancellation F w σ f)
    (hi : ∀ᶠ r in atTop, Integrable (jordanTwistedCutoff F χ β f r) ((M).prod κ)) :
    Tendsto (fun r => ∫ p, jordanTwistedCutoff F χ β f r p ∂(M).prod κ) atTop (𝓝 0) := by
  obtain ⟨c,_,he⟩ := exists_jordanTwistedCutoff_boundary F w (X := X) σ μ ν χ hs hw
  have : SFinite (M) := by unfold jordanIdeleMeasure; infer_instance
  have ht := tendsto_integral_jordanTwistedBoundary F ν χ hχ hn hp hχ₁ ρ κ hC hν hD hρ hβ
    (continuous_jordanArchPrimitive F w σ hf hc) (hasCompactSupport_jordanArchPrimitive F w σ hc h)
  have ht' := ht.const_mul (c : ℂ)
  rw [mul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [hi] with r hr
  rw [integral_prod_symm _ hr,← integral_const_mul]
  exact integral_congr_ae (hr.prod_left_ae.mono fun k hk => (he β f h r k hk).symm)

end Langlands.KazhdanPatterson.RankTwoMoments
