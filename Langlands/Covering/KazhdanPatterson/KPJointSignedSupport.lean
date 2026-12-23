import Langlands.Covering.KazhdanPatterson.KPJointSplitSupport
import Langlands.Covering.KazhdanPatterson.KPJointEllipticSupport
import Langlands.Covering.KazhdanPatterson.KPJointSignedAffine

/-! # Support of the signed semisimple coefficients -/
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
local notation "W" => placeSplitOrbitIntegral K hK hρ hmax b m.orbital P.linear

/-- The single height term left by coincident powers, summed over ordered pairs. -/
def splitCollisionWeight : ℂ :=
  ∑ x ∈ R₀ with ¬Function.Injective (x.val ^ n), W (.inl p.place) x

variable [IsLocallyFiniteMeasure α]
  (h : let t := s.tests K (factors p)
       placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
  (ht : ∀ v, MatchesSplitScalar (d.T v))
include h ht

theorem splitSlope_eq :
    P.splitSlope m = c₀ / (2 * n) * (2 * (((n : ℂ) - 1) *
      ∑ x ∈ R₀, splitOrbitIntegral K m.orbital P.linear x)) := by
  unfold splitSlope splitExcess
  rw [Finset.sum_eq_zero (s := (R₀).filter (fun x => ¬Function.Injective (x.val ^ n))) ?_, add_zero]
  intro x hx
  rw [← splitDiagonalMeasures_integral K m x P.linear]
  exact (orbitVanishesAway_split_collision p θ s α h ht P.pair.2.1 P.pair.2.2.1 m x
    (Finset.mem_filter.mp hx).2).ordinary

theorem sum_weight_collision (S : Finset (FinitePlace K)) (x : RegularSplitPair K)
    (hx : ¬Function.Injective (x.val ^ n)) :
    (∑ i : I ⊕ S, W (kpJointPlaces S i).swap x) = W (.inl p.place) x := by
  rw [Fintype.sum_eq_single (Sum.inl p.place : I ⊕ S)]
  · rfl
  intro i hi
  rw [← splitDiagonalMeasures_integral_weight K m hK hρ hmax x P.linear b (kpJointPlaces S i)]
  have hz := orbitVanishesAway_split_collision p θ s α h ht P.pair.2.1 P.pair.2.2.1 m x hx
  exact hz.weighted (kpJointPlaces S i) (fun e => hi ((kpJointPlaces S).injective e)) _
    (localOrbitWeight K hK hρ hmax b (kpJointPlaces S i) x)
    (linearOrbitWeight_normSplit K hK hρ hmax b (kpJointPlaces S i) x)

theorem splitExcess_weight_eq (S : Finset (FinitePlace K)) :
    splitExcess n R₀ (fun x => ∑ i : I ⊕ S, W (kpJointPlaces S i).swap x) =
      ((n : ℂ) - 1) * (∑ x ∈ R₀, ∑ i : I ⊕ S, W (kpJointPlaces S i).swap x) +
        P.splitCollisionWeight m hK hρ hmax b := by
  unfold splitExcess splitCollisionWeight
  exact congrArg (fun z => _ + z) (Finset.sum_congr rfl fun x hx =>
    P.sum_weight_collision m hK hρ hmax b h ht S x (Finset.mem_filter.mp hx).2)

theorem elliptic_sum_eq :
    (∑ x ∈ ellipticSingularRoots P.linear n, ordinaryRegularTerm P.linear μN x) =
      ∑ a ∈ locallyEllipticParameters p P.linear, ordinaryRegularTerm P.linear μN (traceZeroClass a) := by
  apply sum_ellipticSingularRoots_signed p μN θ s α h ht
  rw [P.pair.2.2.1]
  exact hasArchFactor_joint _ _

variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
  (hc : ∀ v, MatchesCenter (d.T v))
include hν hc

theorem semisimpleConstant_signed :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (Eval) S,
      P.semisimpleConstant m hK hρ b = -(c₀ / (2 * n)) *
        (((n : ℂ) - 1) * (∑ x ∈ R₀, ∑ i : I ⊕ S, W (kpJointPlaces S i).swap x) +
          P.splitCollisionWeight m hK hρ hmax b +
          splitLocalDifferences α hK hρ hmax d.T a₀ fl ul P.linear P.cover m b e) +
        ∑ a ∈ locallyEllipticParameters p P.linear, ordinaryRegularTerm P.linear μN (traceZeroClass a) := by
  filter_upwards [P.semisimpleConstant_eq m hK hρ hmax b hν ht hc] with S hS
  intro e
  rw [hS e, P.splitExcess_weight_eq m hK hρ hmax b h ht S, P.elliptic_sum_eq (μN := μN) h ht]

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
