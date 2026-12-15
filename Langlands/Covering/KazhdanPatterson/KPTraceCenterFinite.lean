import Langlands.Covering.KazhdanPatterson.KPTraceSplitFinite
import Langlands.Covering.CentralCoverStandardSplitFinite
import Langlands.Covering.CentralCoverTorusCenterFinite

/-! # Enveloping center criterion for smoothing on the KP quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "hs" => (isConnectedReductive_generalLinear K (Fin (r+1))).smoothDimension_spec
local notation "hc" => adelicDifferentialCommutator_of_smooth K S hs
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors

/-- The center acts by scalars on this representative, with the same scalar
at every point for each central operator. -/
def TraceCenterEigen (f : Q → ℂ) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  ∃ hsm : IsSmoothFunction π (f ∘ q), ∀ Z : AdelicEnvelopingCenter K S hs,
    ∃ a : ℂ, coverEnvelopingValue hc hsm Z.val = a • (f ∘ q)

theorem traceSplitFinite_of_centerFinite :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ f : Q → ℂ, IsSmoothFunction π (f ∘ q) → Langlands.Covering.CentralCover.IsCenterFinite hs hc π (f ∘ q) →
      C.TraceSplitFinite f := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro f hsm hz P
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  have hσ' := isRationalLift_kpCoverRationalLift C.datum C.rationalLift hσ
  have hi : IsLeftInvariantUnder (σ).range (f ∘ q) := by
    rw [range_kpCoverRationalLift C.datum C.rationalLift]
    intro y hy x
    exact congrArg f (LeftCosetSpace.mk_subgroup_mul Δ
      ⟨y, (le_sup_right : C.rationalLift.range ≤ Δ) hy⟩ x)
  obtain ⟨lifts⟩ := nonempty_coverStandardRadicalLifts P cov hσ'
  exact ⟨lifts,fun α => lifts.finite_splitTranslateSpan_of_centerFinite P
    (P.omitSimpleRoot α.val) cov hs hc hsm hi hz⟩

theorem traceCenterFinite_of_eigen :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ f : Q → ℂ, C.TraceCenterEigen f →
      Langlands.Covering.CentralCover.IsCenterFinite hs hc π (f ∘ q) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  intro f he
  obtain ⟨hsm,hZ⟩ := he
  let cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  apply isCenterFinite_of_finiteDimensional_span_coverEnvelopingValue hc cov hsm
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f ∘ q}) (Submodule.span_le.mpr ?_)
  rintro _ ⟨Z,rfl⟩
  obtain ⟨a,ha⟩ := hZ Z
  exact Submodule.mem_span_singleton.mpr ⟨a,ha.symm⟩

variable (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
  (V : Finset (HeightOneSpectrum (𝓞 K)))
variable (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- The enveloping center criterion for smoothing on a discrete label. -/
theorem traceLevelSmoothing_of_centerFinite (hv : ∀ w : {v // v ∉ V},
    (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ), ν ≠ 0 →
      (∀ N : ℕ, ∀ z ∈ kpLabelSpace hν C.ε.val B d t, ∀ f : Q → ℂ, C.TraceSmooth N f →
        (z : Q → ℂ) =ᵐ[ν] f → Langlands.Covering.CentralCover.IsCenterFinite hs hc π (f ∘ q)) →
      C.traceLevelSmoothing hr h1 V D m ν hν B d t := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin B d t hne hb
  apply C.traceLevelSmoothing_of_splitFinite hr h1 V D m hv ν hν B d t hne
  intro N z hz f hf he
  exact C.traceSplitFinite_of_centerFinite f hf.2.choose (hb N z hz f hf he)

end Langlands.KazhdanPatterson.KPTraceCoverData
