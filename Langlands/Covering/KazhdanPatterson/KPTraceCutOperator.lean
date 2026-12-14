import Langlands.Covering.KazhdanPatterson.KPTraceCentralRange
import Langlands.Covering.KazhdanPatterson.KPTraceRationalSupport
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSpan
import Langlands.TraceFormula.AdelicFactorizationLocalControl

/-! # Cut operators in the spectral realization -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Global TraceFormula QuotientIntegration Analysis Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

namespace KPTraceCentralTest
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Γ : Subgroup G} [DiscreteTopology Γ] (s : KPTraceCentralTest Γ)
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (π : Representation ℂ G E)

/-- The integrated operator, its symmetries and its trace in the compatible quotient model. -/
def RealizesCut (T : E →L[ℂ] E) : Prop :=
  (∀ x, T x = ∫ g, s.cut g • π g x ∂μ) ∧
  (∀ z : Subgroup.center G, ∀ x, π z.val (T x) = (s.ω z : ℂ) • T x) ∧
  (∀ k, (∀ g, s.f (k * g) = s.f g) → ∀ x, π k (T x) = T x) ∧
  (IsTraceClass T → kpTraceOperatorTrace Γ μ s.cut (operatorTrace T))

omit [IsTopologicalGroup G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [DiscreteTopology Γ] in
theorem cut_left (k : G) (hk : ∀ g, s.f (k * g) = s.f g) (g : G) :
    s.cut (k * g) = s.cut g := by
  unfold cut kpTraceCutoffAverage
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only [Subgroup.subtype_apply]
    rw [← mul_assoc z.val k g, ← Subgroup.mem_center_iff.mp z.property k, mul_assoc k, hk]

theorem exists_realizesCut (ν : Measure (LeftQuotient Γ)) (hν : IsCompatible Γ μ Measure.count ν)
    (U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] E)
    (hU : ∀ g x, U (quotientRightRegular Γ ν hν.right_invariant g x) = π g (U x)) :
    ∃ T, s.RealizesCut μ π T := by
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := hν.regular
  let := s.finite
  obtain ⟨hc, hf⟩ := kpTraceCutoffAverage_compact (Γ.subgroupOf (Subgroup.center G))
    (Subgroup.center G).subtype s.ω s.μ continuous_subtype_val s.continuous_char s.cutoff s.continuous s.compact
  have hi : Integrable s.cut μ := hc.integrable_of_hasCompactSupport hf
  let ρ := quotientRightRegular Γ ν hν.right_invariant
  have hn := norm_quotientRightRegular_apply Γ ν hν.right_invariant
  have ha := aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ
  let I := integratedIsometricAction μ ρ hn ha s.cut hi
  let T := isometryConj U I
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := U.surjective y
    rw [show T (U x) = U (I x) from isometryConj_apply U I x]
    change U.toContinuousLinearEquiv (∫ g, s.cut g • ρ g x ∂μ) = _
    rw [← ContinuousLinearEquiv.integral_comp_comm]
    apply integral_congr_ae
    exact Eventually.of_forall fun g => by
      change U (s.cut g • ρ g x) = _
      rw [map_smul, hU]
  · intro z y
    obtain ⟨x, rfl⟩ := U.surjective y
    have he : ρ z.val (I x) = (s.ω z : ℂ) • I x := s.central_range μ ν hν.right_invariant x
      (continuous_quotientRightRegular_apply Γ ν hν.right_invariant x) z
    rw [show T (U x) = U (I x) from isometryConj_apply U I x, ← hU, he, map_smul]
  · intro k hk y
    obtain ⟨x, rfl⟩ := U.surjective y
    have he : ρ k (I x) = I x := integratedIsometricAction_leftFixed μ ρ hn ha s.cut hi k
      (s.cut_left k hk) x
    rw [show T (U x) = U (I x) from isometryConj_apply U I x, ← hU, he]
  · intro ht
    have he : isometryConj U.symm T = I := by
      ext1 x
      change U.symm (U (I (U.symm (U x)))) = I x
      rw [U.symm_apply_apply, U.symm_apply_apply]
    have ht' := isTraceClass_isometryConj U.symm T ht
    have hh := operatorTrace_isometryConj U.symm T ht
    rw [he] at ht' hh
    exact ⟨ν, hν, I, fun _ => rfl, ht', hh⟩
end KPTraceCentralTest

section Cover
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "H" => Lp ℂ 2 ν

/-- The cut test on the split quotient defines an operator on the automorphic
space with the required central character and level. -/
theorem exists_kpTraceCoverOperator (hne : ν ≠ 0) [IsFiniteMeasure ν]
    (η : Subgroup.center D.cocycle.Extension →* ℂˣ) (ε : A →* ℂˣ)
    (hε : ∀ a, η ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε a) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [DiscreteTopology Γ] [MeasurableSpace M] [BorelSpace M]
      (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (s : KPTraceCentralTest Γ),
      (∀ (z : Subgroup.center D.cocycle.Extension) (y : Subgroup.center M),
        q z.val = y.val → s.ω y = η z) →
      ∃ T : H →L[ℂ] H, s.RealizesCut μ (kpSplitCentreQuotientAction D ν hν) T ∧
        (∀ x, T x ∈ kpCentralEigenspace hν η) ∧ (∀ x, T x ∈ kpGenuineL2 ν hν ε) ∧
        (∀ k : D.cocycle.Extension, (∀ g, s.f (q k * g) = s.f g) →
          ∀ x, kpL2RightAction ν hν k (T x) = T x) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  intro _ _ _ _ _ _ μ _ _ s hs
  obtain ⟨ρ, hρ, U, hU⟩ := exists_kpSplitCentreQuotient_intertwiner D σ hOpen ν hν hne μ
  obtain ⟨T, ht⟩ := s.exists_realizesCut μ (kpSplitCentreQuotientAction D ν hν) ρ hρ U hU
  have hz (x : H) : T x ∈ kpCentralEigenspace hν η := by
    intro z
    have hc : q z.val ∈ Subgroup.center M := by
      apply Subgroup.mem_center_iff.mpr
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property g]
    rw [← hs z ⟨_, hc⟩ rfl]
    exact ht.2.1 ⟨_, hc⟩ x
  refine ⟨T, ht, hz, ?_, fun k hk x => ht.2.2.1 (q k) hk x⟩
  intro x a
  rw [← hε]
  exact hz x ⟨_, D.cocycle.inl_mem_center a⟩

end Cover
end Langlands.KazhdanPatterson
