import Langlands.Covering.KazhdanPatterson.KPArchJointSmoothModel
import Langlands.Covering.KazhdanPatterson.KPJointLevelSmooth
import Langlands.Covering.KazhdanPatterson.KPRankTwoGenuineLevelTrace

/-! # The smooth signed test and its genuine trace at fixed level -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Analysis.OperatorIdeals
namespace KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n) (hV : V.Nonempty)
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
open Langlands.Global.ArchimedeanGL Langlands.Archimedean
open scoped Manifold ContDiff Matrix.Norms.Operator _root_.InnerProductSpace CompactlySupported
local notation "Z" => kpPureArchimedeanSubgroup D
local notation "E" => ArchimedeanMatrix K 2
local notation "I" => 𝓘(ℝ, E)
attribute [local instance] jointArchChart

/-- The joint covering chart turns a smooth expression on each sheet into a smooth test. -/
theorem jointArch_smooth_of_mixed {u : Z → ℂ} (h : HasSmoothMixedModel C u) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ u := by
  intro z
  obtain ⟨F,hF,hEq⟩ := h z
  exact (hF.comp z (C.jointArch_projection_smooth z)).congr_of_eventuallyEq hEq

variable {𝕜 : Type} [RCLike 𝕜] {P : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData P C he) (hd : ∀ v, HasRadialModel (d.T v))
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)

/-- Signed transfer as a compactly supported smooth function on the pure cover. -/
def jointSignedTest (hd : ∀ v, HasRadialModel (d.T v)) : ManifoldTestFunction I Z :=
  ⟨d.kernel μ s, C.jointArch_smooth_of_mixed (d.smoothMixedModel μ s hd), (d.regularity μ s).2⟩

variable [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (η : Measure (kpFiniteAdelicCover C.datum)) [η.IsHaarMeasure]
variable [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
    [β.IsHaarMeasure]
local notation "B" => C.genuineArchKernel hν β (d.kernel μ s) (d.integrable μ s β)

include hV hd in
theorem genuineLevelTraceClass_signed (h : C.HasSmoothLevelBounds hν η β) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    haveI : ∀ v, IsTopologicalGroup ((G) v) := tg
    KPGenuineLevelTraceClass («G» := G) hν C.ε.val j₀ (C.outsideLevel V hv) j B := by
  let f := C.jointSignedTest d μ s hd
  exact C.genuineLevelTraceClass_of_smooth hν V hv hV S η β h _ (d.integrable μ s β)
    f.contMDiff f.hasCompactSupport

variable [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((σ) v) (S v)
local notation "hc" => fun v : V => C.continuous_twisted_orbit v.val (S v) ν hν hfin

include hV hd in
/-- Fixed-level bounds for smooth factors give the genuine realization on all mixed words. -/
theorem isGenuineTrace_signed (h : C.HasSmoothLevelBounds hν η β) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    C.IsGenuineTrace (A := G) V hv hν m j (C.genuineLevelTrace (A := G) V hv hν m j hc B) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  have : ∀ v, T2Space ((G) v) := fun v => (S v).t2Space
  have : ∀ v, LocallyCompactSpace ((G) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace ((G) v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion 2
    exact (S v).totallyDisconnectedSpace
  refine C.isGenuineTrace_genuineLevelTrace (A := G) V hv hν m j hc B ?_ ?_ ?_ ?_
  · intro p q hpq g b
    exact kpFinitePlaceAdelicEmbedding_commute (hJ := C.hJ) (hs := C.hs) (fun h => hpq (Subtype.ext h))
      (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 C.hc C.ρ g) (kpFinitePlaceTwistedCoverEquiv hζ q.val 0 C.hc C.ρ b)
  · intro p g w b
    exact kpFinitePlaceAdelicEmbedding_commute (hJ := C.hJ) (hs := C.hs)
      (fun h : p.val = w.val => w.property (h ▸ p.property))
      (kpFinitePlaceTwistedCoverEquiv hζ p.val 0 C.hc C.ρ g) (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ b)
  · exact fun p g => C.genuineArchKernel_comm hν β (d.kernel μ s) (d.integrable μ s β) p.val g
  · exact C.genuineLevelTraceClass_signed hν V hv hV S d hd μ s η β h

end KPTraceCoverData
end Langlands.KazhdanPatterson
