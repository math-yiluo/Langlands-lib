import Langlands.Covering.KazhdanPatterson.KPJointSignedWordPair

/-! # Affine term of a signed word away from Jordan classes -/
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
variable (V : Finset (FinitePlace K))
open KPArchRadial Langlands.Covering.CentralCover BaseChange
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis.OperatorIdeals Correspondence Unramified JacquetLanglands
open scoped NNReal
open HarmonicAnalysis.Distribution
variable (hv : ∀ w : {v : FinitePlace K // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable (α : Measure ℝ≥0ˣ)
open RankTwoMoments Langlands.QuotientIntegration GeneralLinearGroupPoints
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open _root_.AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj CompactlySupported
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "Y" => LeftQuotient Δ
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
variable {𝕜 : Type} [RCLike 𝕜] {p : ArchimedeanPlaceModel K 𝕜} {he : Even n}
    (d : SignedTransferData p C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (θ : Measure (InfiniteAdelicGL K 2)) [θ.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
local notation "a₀" => signedJointSource p θ s
local notation "N" => AdelicGL.determinantNormOne K 2
variable (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
  (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
local notation "fl" => kpJointWordLinear (tameLetters l) (kpJointFiniteLinear V f)
local notation "ul" => C.jointTameTest hv (tameLetters l) (kpJointFiniteCover C V u)
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Global.AdelicSiegelFactors
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped _root_.Topology
attribute [local irreducible] family
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
variable {C V hv α d θ s f u l}
namespace SignedWordPair
variable (P : C.SignedWordPair V hv α d θ s f u l)
local notation "G₀" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
private local instance : IsAffine (G₀).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G₀).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : SecondCountableTopology (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.2.1
private local instance : LocallyCompactSpace (AdelicGL K 2) := (kpTrace_adelic_topology K 2).2.1
private local instance : T2Space (AdelicGL K 2) := (kpTrace_adelic_topology K 2).1
private local instance : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace N := (kpTrace_adelic_topology K 2).2.2.2
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
    {L : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
    (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) L)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
    (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) L)
    (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "J" => splitQuotientCutoff K hK hρ b
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)
local notation "R₀" => splitPairsOver (ordinaryClasses K P.linear)
local notation "I" => NumberField.InfinitePlace K
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K
local notation "Eval" => fun S : Finset (FinitePlace K) => ∀ x : RegularSplitPair K,
  OrbitEvaluationData S (δ x.val) (splitDiagonalMeasures K m x).orbital

/-- The contribution of the regular split orbits to the linear coefficient. -/
def splitSlope : ℂ :=
  c₀ / (2 * n) * (2 * splitExcess n R₀ (splitOrbitIntegral K m.orbital P.linear))

/-- Constant term before the word normalization and before restoring Jordan
classes. Its evaluation is independent of finite place selections. -/
def semisimpleConstant : ℂ :=
  limUnder atTop fun r : ℝ => periodDifferenceWithoutJordan C P.linear P.cover (J r) -
    (r : ℂ) * P.splitSlope m

/-- The Jordan discrepancy for repeated eigenvalues, without the word scale. -/
def jordan (A : Set Y) : ℂ := ordinaryJordanPeriod P.linear A - n * coverJordanPeriod C P.cover A

variable [IsLocallyFiniteMeasure α]
  (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
  (ht : ∀ v, MatchesSplitScalar (d.T v)) (hc : ∀ v, MatchesCenter (d.T v))
include hmax hν ht hc

theorem semisimpleConstant_eq :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (Eval) S,
      P.semisimpleConstant m hK hρ b = -(c₀ / (2 * n)) *
        (splitExcess n R₀ (fun x => ∑ i : I ⊕ S,
          placeSplitOrbitIntegral K hK hρ hmax b m.orbital P.linear (kpJointPlaces S i).swap x) +
          splitLocalDifferences α hK hρ hmax d.T a₀ fl ul P.linear P.cover m b e) +
        ∑ x ∈ ellipticSingularRoots P.linear n, ordinaryRegularTerm P.linear μN x := by
  filter_upwards [tendsto_periodDifferenceWithoutJordan α hK hρ hmax m b hν P.pair ht P.schwartz V hv hc]
    with S hS
  exact fun e => (hS e).limUnder_eq

theorem tendsto_semisimpleConstant :
    Tendsto (fun r : ℝ => periodDifferenceWithoutJordan C P.linear P.cover (J r) -
      (r : ℂ) * P.splitSlope m) atTop (𝓝 (P.semisimpleConstant m hK hρ b)) := by
  obtain ⟨S,hS⟩ := (tendsto_periodDifferenceWithoutJordan α hK hρ hmax m b hν P.pair ht P.schwartz V hv hc).exists
  obtain ⟨e⟩ := nonempty_splitPairOrbitData m S
  unfold semisimpleConstant splitSlope
  rw [(hS e).limUnder_eq]
  exact hS e

/-- An affine estimate for the Jordan terms restores the full normalized
geometric limit at this word. -/
theorem tendsto_of_jordan {a c : ℂ}
    (hj : Tendsto (fun r : ℝ => P.jordan (J r) - (r : ℂ) * a) atTop (𝓝 c)) :
    Tendsto (fun r : ℝ => C.signedPeriodDifference V hv α d θ s (J) f u r l -
      (r : ℂ) * (jointMomentScale V l * (P.splitSlope m + a))) atTop
      (𝓝 (jointMomentScale V l * (P.semisimpleConstant m hK hρ b + c))) := by
  have hs := P.tendsto_semisimpleConstant m hK hρ hmax b hν ht hc
  refine ((hs.add hj).const_mul (jointMomentScale V l)).congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  erw [P.period_eq (J) r]
  unfold jordan
  ring

local notation "Words" => List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ)

/-- Only the sum of the two normalized constant terms needs a common spectral
correction. The two slopes may depend arbitrarily on the word. -/
theorem spectralAsymptotic (A : ∀ l, C.SignedWordPair V hv α d θ s f u l)
    (c : Words → ℂ)
    (hj : ∀ l, ∃ a : ℂ, Tendsto (fun r : ℝ => (A l).jordan (J r) - (r : ℂ) * a) atTop (𝓝 (c l)))
    (h : SpectralCorrection V (fun l => jointMomentScale V l *
      ((A l).semisimpleConstant m hK hρ b + c l))) :
    SpectralAsymptotic V 0 (C.signedPeriodDifference V hv α d θ s (J) f u) := by
  refine ⟨_,h,fun l => ?_⟩
  obtain ⟨a,ha⟩ := hj l
  refine ⟨jointMomentScale V l * ((A l).splitSlope m + a),?_⟩
  simpa only [Pi.zero_apply, zero_add] using (A l).tendsto_of_jordan m hK hρ hmax b hν ht hc ha

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
