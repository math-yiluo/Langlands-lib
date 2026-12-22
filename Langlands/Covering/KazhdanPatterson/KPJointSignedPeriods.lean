import Langlands.Covering.KazhdanPatterson.KPJointSignedCover
import Langlands.Covering.KazhdanPatterson.KPJointSignedOrdinary
import Langlands.Covering.KazhdanPatterson.KPJointSignedComparison

/-! # The signed comparison on a common cutoff -/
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
open Langlands.ClassFieldTheory.Global.Artin
open Langlands.Global.ArchimedeanGL
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

/-- The ordinary diagonal period before multiplication by the Haar and word scales. -/
def signedOrdinaryPeriod (p : ArchimedeanPlaceModel K 𝕜) (B : ℝ → Set Y)
    (f : ∀ v : V, (F) v → ℂ) (R : ℝ) (l : Words) : ℂ :=
  ∫ q in B R, twistedKernelDiagonal Δ (MonoidHom.id _) (fun _ h => h)
    (kpJointLinearTest (kpJointSplitSource α (signedJointSource p θ s))
      (kpJointWordLinear (tameLetters l) (kpJointFiniteLinear V f))) q ∂ordinaryPeriodMeasure K 1

/-- Geometric discrepancy for the signed pair, with the same word and the same
window on both sides. The factor on the covering integral is the degree. -/
def signedPeriodDifference (B : ℝ → Set Y) (f : ∀ v : V, (F) v → ℂ)
    (u : ∀ v : V, (G) v → ℂ) (R : ℝ) (l : Words) : ℂ :=
  jointMomentScale V l * (signedOrdinaryPeriod V α θ s p B f R l -
    n * C.coveringPeriod (C.signedCoverTest V hv α d θ s u l) (B R))

private local instance (v : V) : MeasurableSpace ((F) v) := borel _
private local instance (v : V) : BorelSpace ((F) v) := ⟨rfl⟩
private local instance : T2Space (FiniteAdelicGL K 2) := finiteAdelicGL_t2Space K 2
private local instance : SecondCountableTopology (FiniteAdelicGL K 2) :=
  (finiteHomeomorph K 2).symm.toHomeomorph.secondCountableTopology
private local instance : SecondCountableTopology (InfiniteAdelicGL K 2) := ArchimedeanUnitary.infiniteGL_secondCountableTopology K 2
variable [CompactSpace (AdeleQuotient K)] [T2Space (AdelicGL K 2)]
    [(Measure.map (normOneAdelicHomeomorph K (1+1))
      (Measure.haar : Measure (normOneSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of K))))).IsHaarMeasure]
    [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)]
    (τ : Measure (FiniteAdelicGL K 2)) [τ.IsHaarMeasure]
    (b : ∀ w : FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (hb : ∀ w, Continuous (b w) ∧ Continuous (b w).symm)
    (m₀ : ∀ v : V, Measure (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion))
    [∀ v, (m₀ v).IsHaarMeasure]
local notation "matchAt" => fun (f : ∀ v : V, (F) v → ℂ) (u : ∀ v : V, (G) v → ℂ) =>
  ∀ v : V, IsAntiGenuine (inl ((σ) v)) ((ε) v.val).val (u v) ∧
    KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val) ((κ) v.val) ((χ) v.val) 0 (f v) (u v)

include hV τ in
/-- The geometric discrepancy and the continuous lines at the initial covering
kernel suffice for a genuine realization with one normalization for all matches. -/
theorem signedComparison_of_periods (hbK : ∀ w (x : K), b w (algebraMap K _ x) = algebraMap K _ x)
    (hfix : KPRankTwoFixedLevelTraceClassStatement) (A : C.CoverPeriodModel hν ρ₀)
    (hρ : C.ProjectionMeasure (δ₀) ρ₀) (B : ℝ → Set Y) (ho : HasOrdinaryPeriodExpansion α B)
    (heB : ∀ x, ∀ᶠ R in atTop, x ∈ B R)
    (hd : ∀ v, HasRadialModel (d.T v)) (ht : ∀ v, MatchesSplitScalar (d.T v))
    (h : C.HasSmoothLevelBounds hν τ₀ β) :
    letI : ∀ v, TopologicalSpace ((G) v) := top
    letI : ∀ v, IsTopologicalGroup ((G) v) := tg
    letI : ∀ v, SecondCountableTopology ((G) v) := sc
    let P := fun (f : ∀ v : V, SchwartzBruhat ((F) v)) (u : ∀ v : V, SchwartzBruhat ((G) v)) =>
      (matchAt) (fun v => f v) (fun v => u v)
    (∀ f u, P f u →
      A.HasInitialLines hv B (kpJointCoverTest d.T (kpJointSplitSource α a₀)
        (kpJointFiniteCover C V (fun v => u v))) ∧
      SpectralAsymptotic V 0 (C.signedPeriodDifference V hv α d θ s B (fun v => f v) (fun v => u v))) →
    let t := s.tests K (factors p)
    ∃ T : (∀ v : V, SchwartzBruhat ((G) v)) → Words → ℂ,
      C.IsGenuineTrace (A := G) V hv hν m j T ∧
      HasNormalizedComparison V P T (kpSignedOrdinaryTrace K V b hb θ t.1 t.2 s.coeff m₀) := by
  let : ∀ v, TopologicalSpace ((G) v) := top
  have : ∀ v, IsTopologicalGroup ((G) v) := tg
  have : ∀ v, SecondCountableTopology ((G) v) := sc
  intro P hA t
  refine ⟨_, C.isGenuineTrace_signed hν V hv hV S d hd θ s τ₀ β m h, ?_⟩
  refine HasNormalizedComparison.of_periods (n := n)
    (kpJointLinearNormalization_ne_zero n V τ m₀ hv θ α (δ₀))
    (C.jointCoverNormalization_ne_zero V β hv hV S τ₀ m α ρ₀) ?_
  intro f u hm
  obtain ⟨hi,hg⟩ := hA f u hm
  have hf := kpJointFiniteData_of_selected C V (fun v => f v) (fun v => u v)
    (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) hv hm
  have hs := kpJointFiniteSchwartz_of_selected C V hv S f u
  have hu := kpJointFiniteUnits.selected C V (fun v => f v) (fun v => u v)
  refine ⟨signedOrdinaryPeriod V α θ s p B (fun v => f v),
    fun R l => C.coveringPeriod (C.signedCoverTest V hv α d θ s (fun v => u v) l) (B R), ?_, ?_, hg⟩
  · exact HasOrdinaryPeriodExpansion.signed V n τ m₀ hv b hb hbK f θ p s ho hfix hf hs hu
  · exact C.signedCoverTest_spectralAsymptotic hν V hv ρ₀ hV β S τ₀ m α d θ s A hρ B
      ho.1 heB hd ht h f u hm hi

end Langlands.KazhdanPatterson.KPTraceCoverData
