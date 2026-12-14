import Langlands.Covering.KazhdanPatterson.KPTraceMatchedTests
import Langlands.Covering.KazhdanPatterson.KPTraceRationalSupport
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof

/-! # Operator comparison at fixed central characters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global GroupScheme
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
section Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- The cut test has regular elliptic rational support and defines a trace-class operator. -/
def kpTraceCentralTrace (Γ : Subgroup G) [DiscreteTopology Γ] (σ : RationalGL K r →* G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (s : KPTraceCentralTest Γ) (l : ℂ) : Prop :=
  kpTraceRationalSupport σ s.cut ∧ kpTraceOperatorTrace Γ μ s.cut l

variable {Γ : Subgroup G} [DiscreteTopology Γ] {σ : RationalGL K r →* G}
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

theorem kpTraceCentralTrace.expansion {s : KPTraceCentralTest Γ} {l : ℂ}
    (ht : kpTraceCentralTrace Γ σ μ s l) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (p : G →* AdelicGL K r) (hp : Continuous p) (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (hgeom : ∀ x : RationalGL K r, IsRegularElliptic x →
      IsCompactTwistedCentralizerQuotient Γ (ContinuousMulEquiv.refl G) (σ x) ∧
      IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) (σ x))) :
    kpTraceFiniteExpansion Γ σ μ s.cut l := by
  let := s.finite
  obtain ⟨hc, hf⟩ := kpTraceCutoffAverage_compact (Γ.subgroupOf (Subgroup.center G))
    (Subgroup.center G).subtype s.ω s.μ continuous_subtype_val s.continuous_char s.cutoff s.continuous s.compact
  exact ht.2.expansion hi hΓ p hp hσ hgeom hc hf ht.1
end Abstract

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

set_option maxHeartbeats 1500000 in
/-- Compare traces of the integrated actions for matched full tests when the two cut tests have
regular elliptic rational support. Haar measure on the linear group is the pushforward. -/
theorem kpTraceMatchedTests.operatorComparison (hr : 0 < r)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K r
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {l b : ℂ},
      kpTraceCentralTrace Δ R ν s l → kpTraceCentralTrace Γ ((q).comp σ) μ t b →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      kpTraceMatchedTests C hr.ne' s.full t.full → b = l := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K r
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
  intro _ _ _ _ μ _ _ ν _ _ hm s t l b hl hb ha ht
  have hA (a : rootsOfUnity n K) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨hsc,hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj hr.ne' hA
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne'
  let := hq.locallyCompactSpace
  let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  refine kpTraceMatchedTests.compare C kpGoodRegularSupport hr hm s t ?_ ?_ ha ht
  · refine hl.expansion kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
      (H).subtype continuous_subtype_val (fun _ => rfl) ?_
    intro x hx
    exact ⟨adelicRegularCentralizerCompactQuotient K r x hx.2 hx.1,
      isClosed_normOneRationalConjugacyOrbit K r hr.ne' x hx.1 (R x) rfl⟩
  · exact hb.expansion (kpTraceSplitEmbedding_injective D σ hσ hr.ne') (kpTraceSplitEmbedding_range D σ)
      ((H).subtype.comp (kpSplitCentreQuotientProjection D hr.ne'))
      (continuous_subtype_val.comp hq.continuous) (kpSplitCentreQuotientProjection_rational D σ hσ hr.ne')
      (kpSplitCentreRational_compact_closed D σ hσ C.levels C.proj hr.ne' hA)

end Langlands.KazhdanPatterson
