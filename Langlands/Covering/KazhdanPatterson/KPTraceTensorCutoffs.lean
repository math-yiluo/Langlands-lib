import Langlands.Covering.KazhdanPatterson.KPTraceTensorDescent
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicMatching
import Langlands.Covering.KazhdanPatterson.KPTraceEllipticSupport

/-! # Central cutoffs for the two adelic tensor tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory MeasureTheory.Measure Global TraceFormula QuotientIntegration
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction
section Existence
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "A" => Subgroup.center H
local notation "B" => Subgroup.center M

/-- The two partitions of unity over the respective rational central subgroups. -/
def Cutoffs (w : A → ℂ) (v : B → ℂ) : Prop :=
  letI := C.topology
  letI := (D).adelicTopology
  kpTraceCutoff ((Δ).subgroupOf A) w ∧ kpTraceCutoff ((Γ).subgroupOf B) v

/-- The weights can be chosen independently of both tests and both characters. -/
theorem exists_cutoffs (hr : r ≠ 0) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ (ν : Measure (KPAutomorphicQuotient D σ)), IsKPQuotientRightInvariant D σ ν →
      ν ≠ 0 → IsFiniteMeasure ν → ∃ w v, C.Cutoffs w v := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K r
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr
  intro ν hν hn hfin
  obtain ⟨_,_,_,_,_,_,hg,hg',hg'',hh,_,_,_,hm,hm',hm''⟩ := C.tensorTopology hr
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  let : MeasurableSpace B := borel _
  have : BorelSpace B := ⟨rfl⟩
  obtain ⟨L,hL,hcov⟩ := kpTrace_split_center_compact D σ hσ hr C.levels C.proj
    (fun a => Subtype.ext a.property) ν hν hn
  obtain ⟨v,hv⟩ := exists_kpTraceRationalCutoff Γ hL hcov
  obtain ⟨T,hT,hlin⟩ := kpTrace_linear_center_reduction D σ hσ hr
  have ht : ∀ z ∈ A, ∃ a ∈ Δ, a ∈ A ∧ a * z ∈ T := by
    intro z hz
    obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,hc,hx⟩ := hlin z hz
    exact ⟨kpSplitCentreQuotientProjection D hr (q (σ x)),⟨x,(kpSplitCentreQuotientProjection_rational D σ hσ hr x).symm⟩,hc,hx⟩
  obtain ⟨w,hw⟩ := exists_kpTraceRationalCutoff Δ hT ht
  exact ⟨w,v,hw,hv⟩

end Existence

open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "A" => Subgroup.center H
local notation "B" => Subgroup.center M
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

/-- Compare traces of the compact cutoff averages using matching of the
full central averages and ellipticity of the original tests. -/
theorem Cutoffs.compare {w : A → ℂ} {u : B → ℂ} (hw : C.Cutoffs w u) (v : FinitePlace K) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K (r+1)
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      μ.map P = ν →
      ∀ {a : Measure A} [a.IsHaarMeasure] {b : Measure B} [b.IsHaarMeasure]
        {φ : A →* ℂˣ} {ψ : B →* ℂˣ} {F : H → ℂ} {U : M → ℂ} {l t : ℂ},
      kpTraceRationalCharacter Δ φ → kpTraceRationalCharacter Γ ψ →
      C.MatchedCentralAverages a b φ ψ F U →
      kpTraceEllipticAt v (MonoidHom.id H) F → kpTraceEllipticAt v P U →
      kpTraceOperatorTrace Δ ν (kpTraceCutoffAverage (A).subtype φ a w F) l →
      kpTraceOperatorTrace Γ μ (kpTraceCutoffAverage (B).subtype ψ b u U) t → t = l := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ _ _ μ _ _ ν _ _ hμ a _ b _ φ ψ F U l t hφ hψ hm hf hu hl ht
  obtain ⟨_,_,_,_,_,_,hg,hg',hg'',_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨hc,hk,hc',hk',hε,hmatch⟩ := hm
  exact kpTraceMatchedTests.operatorComparison_of_ellipticAt C (Nat.succ_pos r) v hμ
    (hφ.test a hw.1 hc hk) (hψ.test b hw.2 hc' hk') hf hu hl ht hε hmatch

end Langlands.KazhdanPatterson.KPTraceCoverData
