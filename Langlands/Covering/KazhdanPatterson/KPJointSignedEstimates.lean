import Langlands.Covering.KazhdanPatterson.KPJointSignedPeriods
import Langlands.Covering.KazhdanPatterson.KPJointCofinalLevels

/-! # Period estimates uniform in the selected local models -/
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
    [MeasurableSpace (kpFiniteAdelicCover C.datum)] [BorelSpace (kpFiniteAdelicCover C.datum)]
    (τ₀ : Measure (kpFiniteAdelicCover C.datum)) [τ₀.IsHaarMeasure]
local notation "F" => fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion
variable [β.IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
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
open Langlands.ClassFieldTheory.Global.Artin
open Langlands.Global.ArchimedeanGL
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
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
open Langlands.TraceFormula.ArchimedeanUnitary
private local instance : MeasurableSpace (InfiniteAdelicGL K 2) := borel _
private local instance : BorelSpace (InfiniteAdelicGL K 2) := ⟨rfl⟩
private local instance : MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜) := borel _
private local instance : BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜) := ⟨rfl⟩
variable (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    (B : ℝ → Set (LeftQuotient (adelicDeterminantNormOneRational K (1+1))))
    {C hν ρ₀} (A : C.CoverPeriodModel hν ρ₀)

/-- The two period estimates for cancelling pairs, imposed on the actual finite
functions extended by units. This formulation uses no local splitting data or
selected Haar measures. -/
def CoverPeriodModel.HasSignedEstimates : Prop :=
  ∀ s : KPSplitPair K,
    let t := s.tests K (factors p)
    let mass := placeMass p θ (unitaryLaw p)
    mass t.1 + s.coeff * mass t.2 = 0 →
    ∀ (f : ∀ v : V, (F) v → ℂ) (u : ∀ v : V, (G) v → ℂ),
      kpJointFiniteData C (kpJointFiniteLinear V f) (kpJointFiniteCover C V u) →
      kpJointFiniteSchwartz C (kpJointFiniteLinear V f) (kpJointFiniteCover C V u) →
      A.HasInitialLines hv B (kpJointCoverTest d.T (kpJointSplitSource α (signedJointSource p θ s))
        (kpJointFiniteCover C V u)) ∧
      SpectralAsymptotic V 0 (C.signedPeriodDifference V hv α d θ s B f u)

variable {A B θ α d V hv β τ₀}
include hV τ in
/-- Once the estimates hold, choose ordinary measures before testing any signed
pair. The arbitrary selected covering models enter only in realizing the traces. -/
theorem CoverPeriodModel.HasSignedEstimates.traceComparison
    (h : A.HasSignedEstimates V hv α d θ B)
    (hbK : ∀ w (x : K), b w (algebraMap K _ x) = algebraMap K _ x)
    (hfix : KPRankTwoFixedLevelTraceClassStatement)
    (hρ : C.ProjectionMeasure (δ₀) ρ₀) (ho : HasOrdinaryPeriodExpansion α B)
    (heB : ∀ x, ∀ᶠ R in atTop, x ∈ B R)
    (hd : ∀ v, HasRadialModel (d.T v)) (ht : ∀ v, MatchesSplitScalar (d.T v))
    (hsq : A.HasCofinalSquares τ₀ β α B) : C.HasSignedTraceComparison b hb hν V hv := by
  have hl := hsq.smoothLevelBounds hρ ho.1 heB
  unfold HasSignedTraceComparison
  intro G₁ S _ L₁ m hm _ _
  let : ∀ v, TopologicalSpace (G₁ v) := fun v => (S v).topology
  have : ∀ v, IsTopologicalGroup (G₁ v) := fun v => (S v).isTopologicalGroup
  have : ∀ v, T2Space (G₁ v) := fun v => (S v).t2Space
  have : ∀ v, LocallyCompactSpace (G₁ v) := fun v => (S v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G₁ v) := fun v => by
    let F₁ := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F₁ 2
    exact (S v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G₁ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₁ v) := fun _ => ⟨rfl⟩
  have : ∀ v, SecondCountableTopology (G₁ v) := fun v => localSplit_secondCountableTopology _ (S v)
  let m₀ : ∀ v : V, Measure ((F) v) := fun _ => Measure.haar
  have hm₀ : ∀ v, (m₀ v).IsHaarMeasure := fun _ => by dsimp [m₀]; infer_instance
  refine ⟨m₀,hm₀,θ,inferInstance,𝕜,inferInstance,p,?_⟩
  intro U mass s t hzero
  refine C.signedComparison_of_periods hν V hv ρ₀ hV β S τ₀ m α d θ s τ b hb m₀ hbK
    hfix A hρ B ho heB hd ht hl ?_
  intro f u hm
  exact h s hzero (fun v => f v) (fun v => u v)
    (kpJointFiniteData_of_selected C V (fun v => f v) (fun v => u v)
      (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) hv hm)
    (kpJointFiniteSchwartz_of_selected C V hv S f u)

end Langlands.KazhdanPatterson.KPTraceCoverData
