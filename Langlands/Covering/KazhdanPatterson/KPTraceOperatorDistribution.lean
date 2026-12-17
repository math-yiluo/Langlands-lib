import Langlands.Covering.KazhdanPatterson.KPTraceRationalSupport
import Langlands.HarmonicAnalysis.Distribution.Basic
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.OperatorTraceProof

/-! # Local distributions from traces on a discrete quotient -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory QuotientIntegration TraceFormula Analysis.OperatorIdeals
open HarmonicAnalysis HarmonicAnalysis.Distribution
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- The operator realizing the trace may be taken on any compatible quotient. -/
theorem kpTraceOperatorTrace.onQuotient {f : G → ℂ} {z : ℂ} (ht : kpTraceOperatorTrace Γ μ f z)
    {ν : Measure (LeftQuotient Γ)} (hν : IsCompatible Γ μ Measure.count ν) :
    ∃ T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν,
      (∀ v, T v = ∫ g, f g • quotientRightRegular Γ ν hν.right_invariant g v ∂μ) ∧
      IsTraceClass T ∧ operatorTrace T = z := by
  obtain ⟨ρ,hρ,T,hT⟩ := ht
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Γ) :=
    ⟨fun _ hS => Measure.count_apply_lt_top.mpr hS.finite_of_discrete⟩
  have : (Measure.count : Measure Γ).IsOpenPosMeasure := ⟨fun _ _ hs => Measure.count_ne_zero hs⟩
  have he : ρ = ν := IsCompatible.unique Subgroup.isClosed_of_discreteTopology hρ hν
  subst ρ
  exact ⟨T,hT⟩

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
private theorem conjugate_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (π : G →* (E →L[ℂ] E)) (hc : ∀ v, Continuous fun g => π g v)
    (f : G → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) (a : G) (v : E) :
    (∫ g, f (a * g * a⁻¹) • π g v ∂μ) =
      π a⁻¹ (∫ g, f g • π g (π a v) ∂μ) := by
  have hi : Integrable (fun g => f g • π g (π a v)) μ := (hf.smul (hc (π a v))).integrable_of_hasCompactSupport (μ := μ) hk.smul_right
  rw [← (π a⁻¹).integral_comp_comm hi]
  let F := fun g => π a⁻¹ (f g • π g (π a v))
  have he : (∫ g, F (a * g * a⁻¹) ∂μ) = ∫ g, F g ∂μ :=
    (integral_mul_left_eq_self (μ := μ) (fun g => F (g * a⁻¹)) a).trans
      (integral_mul_right_eq_self (μ := μ) F a⁻¹)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with g
  have e : π a⁻¹ (π (a * g * a⁻¹) (π a v)) = π g v := by
    have h : a⁻¹ * ((a * g * a⁻¹) * a) = g := by group
    simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun x => π x v) h
  dsimp only [F]
  rw [map_smul, e]

/-- Traces of an equivariant family of tests give an invariant local distribution.
Equivariance only requires that each local conjugation be realized by some global one. -/
def KPTraceOperatorDistributionStatement : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (F : SchwartzBruhat X →ₗ[ℂ] (G → ℂ)),
    (∀ f, Continuous (F f) ∧ HasCompactSupport (F f)) →
    (∀ a : X, ∃ b : G, ∀ f g, F (Hecke.TestFunction.pullback (conjugationHomeomorph a) f) g =
      F f (b * g * b⁻¹)) →
    (∀ f, ∃ z, kpTraceOperatorTrace Γ μ (F f) z) →
    ∃ T : Distribution X, T.IsConjugationInvariant ∧
      ∀ f z, kpTraceOperatorTrace Γ μ (F f) z ↔ T f = z

set_option maxHeartbeats 800000 in
theorem kpTraceOperatorDistribution : KPTraceOperatorDistributionStatement := by
  intro G _ _ _ _ _ _ _ _ Γ _ μ _ _ X _ _ _ F hc he ht
  obtain ⟨_,ν,hν,_⟩ := ht 0
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := hν.regular
  let π := quotientRightRegular Γ ν hν.right_invariant
  have hπ : ∀ v, Continuous fun g => π g v := continuous_quotientRightRegular_apply Γ ν hν.right_invariant
  choose z hz using ht
  choose A ha htc htr using fun f => (hz f).onQuotient hν
  have hint (f) (v) : Integrable (fun g => F f g • π g v) μ :=
    ((hc f).1.smul (hπ v)).integrable_of_hasCompactSupport (hc f).2.smul_right
  let T : Distribution X := {
    toFun := fun f => operatorTrace (A f)
    map_add' := by
      intro f k
      have e : A (f + k) = A f + A k := by
        ext1 v
        simp only [add_apply, ha, map_add, Pi.add_apply, add_smul]
        exact integral_add (hint f v) (hint k v)
      rw [e, operatorTrace_add _ _ (htc f) (htc k)]
    map_smul' := by
      intro c f
      have e : A (c • f) = c • A f := by
        ext1 v
        simp only [smul_apply, ha, map_smul, Pi.smul_apply, smul_assoc]
        exact integral_smul _ _
      rw [e, operatorTrace_smul _ _ (htc f)]
      rfl }
  refine ⟨T,(isConjugationInvariant_iff T).mpr ?_,?_⟩
  · intro a f
    obtain ⟨b,hb⟩ := he a
    have e : A (Hecke.TestFunction.pullback (conjugationHomeomorph a) f) =
        ((π b⁻¹).comp (A f)).comp (π b) := by
      ext1 v
      simp only [ContinuousLinearMap.comp_apply, ha, hb]
      exact conjugate_action π hπ (F f) (hc f).1 (hc f).2 b v
    have hi : (π b).comp (π b⁻¹) = ContinuousLinearMap.id ℂ _ := by
      change π b * π b⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    change operatorTrace (A _) = operatorTrace (A f)
    rw [e, (operatorTraceCyclicity _ _ _ _ _ (htc f)).2.2, hi, ContinuousLinearMap.comp_id]
  · intro f y
    change kpTraceOperatorTrace Γ μ (F f) y ↔ operatorTrace (A f) = y
    constructor
    · intro h
      obtain ⟨B,hB,_,hy⟩ := h.onQuotient hν
      have e : A f = B := by ext1 v; rw [ha,hB]
      exact e.symm ▸ hy
    · intro h
      exact ⟨ν,hν,A f,ha f,htc f,h⟩

end Langlands.KazhdanPatterson
