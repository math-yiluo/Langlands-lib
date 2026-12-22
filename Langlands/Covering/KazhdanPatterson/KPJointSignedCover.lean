import Langlands.Covering.KazhdanPatterson.KPJointCoverInitial
import Langlands.Covering.KazhdanPatterson.KPJointSignedTrace

/-! # Signed test families on the covering quotient -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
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
local notation "H" => Lp ℂ 2 ν
local notation "W" => {v : FinitePlace K // v ∉ V}
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
local notation "σ" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ
local notation "G" => fun v : V => ((σ) v).Extension
local notation "j" => fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "j₀" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
open HarmonicAnalysis.Distribution
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable
    [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    (ρ₀ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum))
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "Words" => List (W × ℕ × ℤ)
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj (by decide)
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
variable (hV : V.Nonempty)
    [MeasurableSpace (kpPureArchimedeanSubgroup C.datum)]
    [BorelSpace (kpPureArchimedeanSubgroup C.datum)] (β : Measure (kpPureArchimedeanSubgroup C.datum))
    (S : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ)))
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (τ₀ : Measure (kpFiniteAdelicCover C.datum)) [τ₀.IsHaarMeasure]
    [∀ v : V, MeasurableSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    [∀ v : V, letI := (S v).topology; BorelSpace (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension]
    (m : ∀ v : V, Measure (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension)
    [∀ v : V, letI := (S v).topology; (m v).IsHaarMeasure]

local notation "top" => fun v : V => (S v).topology
local notation "tg" => fun v : V => (S v).isTopologicalGroup
local notation "sc" => fun v : V => localSplit_secondCountableTopology ((σ) v) (S v)
local notation "hc" => fun v : V => C.continuous_twisted_orbit v.val (S v) ν hν hfin
local notation "F" => fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion
variable [β.IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "κ" => fun v => WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v 0 C.hc C.ρ
local notation "χ" => fun v => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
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
variable [MeasurableSpace (AdelicGL.determinantNormOne K (1+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1+1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (1+1))]
variable {𝕜 : Type} [RCLike 𝕜] {p : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData p C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
local notation "a₀" => signedJointSource p θ s
local notation "A₀" => C.genuineArchKernel hν β (d.kernel θ s) (d.integrable θ s β)
local notation "z₀" => C.jointCoverNormalization V β hv hV S τ₀ m α ρ₀

/-- The same signed archimedean transfer for all words, with the finite letters
inserted before the product is evaluated on the split-centre quotient. -/
def signedCoverTest (u : ∀ v : V, (G) v → ℂ) (l : Words) : M → ℂ :=
  kpJointCoverTest d.T (kpJointSplitSource α a₀)
    (C.jointTameTest hv (tameLetters l) (kpJointFiniteCover C V u))

/-- Continuous lines are needed only for the unmodified selected test. -/
theorem signedCoverTest_spectralAsymptotic (A : C.CoverPeriodModel hν ρ₀)
    (hρ : C.ProjectionMeasure (δ₀) ρ₀) (B : ℝ → Set Y)
    (hb : ∀ R, IsCompact (B R)) (heB : ∀ x, ∀ᶠ R in atTop, x ∈ B R)
    (hd : ∀ v, HasRadialModel (d.T v)) (ht : ∀ v, MatchesSplitScalar (d.T v))
    (h : C.HasSmoothLevelBounds hν τ₀ β) (f : ∀ v : V, SchwartzBruhat ((F) v)) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    ∀ u : ∀ v : V, SchwartzBruhat ((G) v),
    (∀ v : V, IsAntiGenuine (inl ((σ) v)) ((ε) v.val).val (u v) ∧
      KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val) ((κ) v.val) ((χ) v.val) 0 (f v) (u v)) →
    A.HasInitialLines hv B (kpJointCoverTest d.T (kpJointSplitSource α a₀)
      (kpJointFiniteCover C V (fun v => u v))) →
    SpectralAsymptotic V (C.genuineLevelTrace (A := G) V hv hν m j hc A₀ u)
      (fun R l => (jointMomentScale V l * z₀) * C.coveringPeriod
        (C.signedCoverTest V hv α d θ s (fun v => u v) l) (B R)) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  intro u hm hi
  have hf := signedJointSource_spherical p θ s
  have hp := C.jointCoverPresentation hν V hv ρ₀ hV β S τ₀ m α d.T a₀ (d.integrable θ s β)
    hf.1 hf.2.1 ht f u (C.genuineLevelTraceClass_signed hν V hv hV S d hd θ s τ₀ β h) hm
  have hu := kpJointFiniteData_of_selected C V (fun v => f v) (fun v => u v)
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) hv hm
  exact CoverPeriodModel.HasInitialLines.spectralAsymptotic hi hρ hb heB hp
    (hu.antiGenuine d.T (kpJointSplitSource α a₀))

end Langlands.KazhdanPatterson.KPTraceCoverData
