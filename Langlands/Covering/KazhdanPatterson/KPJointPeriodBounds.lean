import Langlands.Covering.KazhdanPatterson.KPJointSignedEstimates
import Langlands.Covering.KazhdanPatterson.KPTraceLinearUnitary
import Langlands.Covering.KazhdanPatterson.KPRankTwoGeometricPeriodAsymptotic

/-! # From estimates on translated split cutoffs to mixed moments -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 300000
set_option Elab.async false
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData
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
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
open HarmonicAnalysis.Distribution
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj (by decide)
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
open RankTwoMoments Langlands.QuotientIntegration GeneralLinearGroupPoints
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CompactlySupported
local notation "Δ" => adelicDeterminantNormOneRational K (1+1)
local notation "Y" => LeftQuotient Δ
local notation "G₀" => GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K)
private local instance : IsAffine (G₀).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (1+1)) _
private local instance : Smooth (G₀).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin (1+1)) _
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "δ₀" => Measure.map (normOneAdelicHomeomorph K (1+1))
  (Measure.haar : Measure (normOneSubgroup K G₀))
private local instance : T2Space (FiniteAdelicGL K 2) := finiteAdelicGL_t2Space K 2
private local instance : SecondCountableTopology (FiniteAdelicGL K 2) :=
  (finiteHomeomorph K 2).symm.toHomeomorph.secondCountableTopology
private local instance : SecondCountableTopology (InfiniteAdelicGL K 2) := ArchimedeanUnitary.infiniteGL_secondCountableTopology K 2
open Langlands.TraceFormula.ArchimedeanUnitary
private local instance : MeasurableSpace (InfiniteAdelicGL K 2) := borel _
private local instance : BorelSpace (InfiniteAdelicGL K 2) := ⟨rfl⟩
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Global.AdelicSiegelFactors
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RepresentedParabolic
open Langlands.Covering.GenuineAutomorphic Langlands.Global.ArchimedeanGL
local notation "N" => AdelicGL.determinantNormOne K (1+1)
local notation "Z" => kpPureArchimedeanSubgroup D
local notation "Q" => kpFiniteAdelicCover D
local notation "𝓕" => family K 2
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace Z := borel _
private local instance : BorelSpace Z := ⟨rfl⟩
private local instance : MeasurableSpace Q := borel _
private local instance : BorelSpace Q := ⟨rfl⟩
private local instance : MeasurableSpace (FiniteAdelicGL K 2) := borel _
private local instance : BorelSpace (FiniteAdelicGL K 2) := ⟨rfl⟩
private local instance : SecondCountableTopology (AdelicGL K (1+1)) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
private local instance : T2Space (AdelicGL K 2) := (kpTrace_adelic_topology K 2).1
private local instance : LocallyCompactSpace Z :=
  (isFiniteCentralCover_kpPureArchimedeanProjection D C.levels C.proj).locallyCompactSpace
private local instance : LocallyCompactSpace Q := (finiteProjection_cover D C.levels C.proj).locallyCompactSpace

/-- Simultaneous covering square bounds and signed period estimates on the
translated split cutoffs. The ordinary spectral expansion selects the cutoff
independently of the tests. -/
def HasJointPeriodBounds (he : Even n) : Prop :=
  ∀ (ρ₀ : Measure M) [ρ₀.IsHaarMeasure], C.ProjectionMeasure (δ₀) ρ₀ →
  ∀ (A : C.CoverPeriodModel hν ρ₀)
    (τ₀ : Measure Q) [τ₀.IsHaarMeasure] (β : Measure Z) [β.IsHaarMeasure]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    (L : Subgroup (AdelicGroupPoints K G₀)) (hL : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) L)
    (hr : Function.Bijective (restrictToTorus K ι₀ ν₀ ∅)) (a : InfiniteAdelicGroupPoints K G₀),
    IsMaximalCompactSubgroup K G₀ L →
    let B := splitQuotientCutoff K hL hr (ofInfinite K G₀ a)
    A.HasCofinalSquares τ₀ β α B ∧
      ∀ {𝕜 : Type} [RCLike 𝕜] (p : ArchimedeanPlaceModel K 𝕜) (d : SignedTransferData p C he),
        (∀ v, MatchesCenter (d.T v)) → (∀ v, MatchesSplitScalar (d.T v)) →
        (∀ v, HasRadialModel (d.T v)) → A.HasSignedEstimates V hv α d θ B

variable [CompactSpace (AdeleQuotient K)]
    (b : ∀ w : FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (hb : ∀ w, Continuous (b w) ∧ Continuous (b w).symm)

theorem signedTraceComparison_of_jointPeriodBounds (he : Even n)
    (hn : ν ≠ 0) (hV : V.Nonempty)
    (hbK : ∀ w (x : K), b w (algebraMap K _ x) = algebraMap K _ x)
    (hfix : KPRankTwoFixedLevelTraceClassStatement) (h : C.HasJointPeriodBounds hν V hv he) :
    C.HasSignedTraceComparison b hb hν V hv := by
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := 1)
  obtain ⟨ρ₀,hρ⟩ := C.exists_projectionMeasure (δ₀)
  have := hρ.1
  have := hρ.2.1
  obtain ⟨A⟩ := C.exists_coverPeriodModel hν hn ρ₀
  let α : Measure ℝ≥0ˣ := Measure.haar
  have : α.IsHaarMeasure := by dsimp [α]; infer_instance
  obtain ⟨L,hL,hr,a,hmax,ho⟩ := exists_hasOrdinaryPeriodExpansion K α
  have heB := eventually_mem_splitQuotientCutoff K hL hr (ofInfinite K G₀ a)
  obtain ⟨hsq,hs⟩ := h ρ₀ hρ A Measure.haar Measure.haar α Measure.haar L hL hr a hmax
  have hp : ∃ (𝕜 : Type) (_ : RCLike 𝕜), Nonempty (ArchimedeanPlaceModel K 𝕜) := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
    rcases ArchimedeanPlaceModel.exists_model w with ⟨p,_⟩ | ⟨p,_⟩
    · exact ⟨ℝ, inferInstance, ⟨p⟩⟩
    · exact ⟨ℂ, inferInstance, ⟨p⟩⟩
  obtain ⟨𝕜,_,⟨p⟩⟩ := hp
  obtain ⟨d,hc,ht,hd⟩ := exists_signedTransferData_radial p C he
  exact (hs p d hc ht hd).traceComparison hV Measure.haar b hb hbK hfix hρ ho heB hd ht hsq

end Langlands.KazhdanPatterson.KPTraceCoverData

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory IsDedekindDomain NumberField
attribute [local instance] trivialCoefficientAction

/-- The two analytic estimates, together with ordinary fixed-level trace class,
suffice for the entire mixed moment family. -/
theorem kpRankTwoSelbergMoments_of_jointPeriodBounds (hfix : KPRankTwoFixedLevelTraceClassStatement)
    (H : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
        (he : Even n) (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
      letI := C.topology
      ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
        (hν : IsKPQuotientRightInvariant _ _ ν), ν ≠ 0 → ∀ [IsFiniteMeasure ν],
      ∀ (V : Finset (HeightOneSpectrum (𝓞 K)))
        (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
          kpNumberFieldTamePlaces (K := K) n),
        V.Nonempty → C.HasJointPeriodBounds hν V hv he) : KPRankTwoSelbergMomentsStatement := by
  apply kpRankTwoSelbergMoments_of_signed hfix
  intro K _ _ _ n _ he hζ C b hb hbK ν hν hn _ V hv hV
  exact C.signedTraceComparison_of_jointPeriodBounds hν V hv b hb he hn hV hbK hfix
    (H K n he hζ C ν hν hn V hv hV)

end Langlands.KazhdanPatterson
