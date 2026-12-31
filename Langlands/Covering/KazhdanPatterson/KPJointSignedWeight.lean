import Langlands.Covering.KazhdanPatterson.KPJointSignedAbel
import Langlands.Covering.KazhdanPatterson.KPJointSplitLiftAbel

/-! # Weighted Abel integrals for the semisimple coefficients -/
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
local notation "N" => AdelicGL.determinantNormOne K 2
variable (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
  (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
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
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)
private local instance : MeasurableSpace (InfiniteCompletion K p.place) := borel _
private local instance : BorelSpace (InfiniteCompletion K p.place) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : T2Space (Adeles K) := adeles_t2Space K
private local instance : CompactSpace (↥(jordanCompact K)) :=
  isCompact_iff_compactSpace.mp (isCompact_jordanCompact K)
variable (μA : Measure (Adeles K)) [μA.IsAddHaarMeasure]
    (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
local notation "R" => rationalDiagonal K
local notation "G" => weightedSplitOrbitIntegral K hK hρ b m.orbital
local notation "W" => fun z => (splitOrbitWeight K hK hρ b z : ℂ)
local notation "R₀" => splitPairsOver (ordinaryClasses K P.linear)
local notation "R₁" => splitPowerPairsOver n (coveringClasses C P.cover)

/-- The ordinary Abel integral weighted at the unipotent coordinate of a regular root. -/
def ordinaryAbelWeight (t : RegularSplitPair K) : ℂ :=
  ∫ x, (W) (splitAbelOrbit K t x) * splitAbelKernel K P.linear (R t.val) x ∂μA.prod μK

/-- In the covering integral the weight uses the coordinate for the power.
The term is zero on a collision of powers. -/
def coverAbelWeight (t : RegularSplitPair K) : ℂ :=
  if hi : Function.Injective (t.val ^ n) then
    ∫ x, (W) (splitAbelOrbit K ⟨_,hi⟩ x) * splitCoverAbelKernel C P.cover (R t.val) x ∂μA.prod μK
  else 0

/-- The split part of the weighted discrepancy in triangular coordinates. -/
def abelWeightDifference : ℂ :=
  (n : ℂ) * (∑' t, P.ordinaryAbelWeight hK hρ b μA μK t) - ∑' t, P.coverAbelWeight hK hρ b μA μK t

omit [BorelSpace (N)] [μA.IsAddHaarMeasure] [μK.IsHaarMeasure] in
theorem abelWeightDifference_eq_sum : P.abelWeightDifference hK hρ b μA μK =
    (n : ℂ) * (∑ t ∈ R₀, P.ordinaryAbelWeight hK hρ b μA μK t) -
      ∑ t ∈ R₁, P.coverAbelWeight hK hρ b μA μK t := by
  unfold abelWeightDifference
  congr 1
  · apply congrArg ((n : ℂ) * ·)
    apply tsum_eq_sum
    intro t ht
    simp only [ordinaryAbelWeight, ← splitOrbitTest_abel K t, splitOrbitTest_eq_zero K P.linear ht,
      Pi.zero_apply, mul_zero, integral_zero]
  · apply tsum_eq_sum
    intro t ht
    unfold coverAbelWeight
    split
    · next hi =>
        simp only [← splitPowerTest_abel C P.cover t hi, splitPowerTest_support (C := C) (U := P.cover) t ht,
          Pi.zero_apply, mul_zero, integral_zero]
    · rfl

variable [IsLocallyFiniteMeasure α]
    (σ : Measure (InfiniteCompletion K p.place)) [σ.IsAddHaarMeasure]
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
    (ht : ∀ v, MatchesSplitScalar (d.T v)) (hc : ∀ v, MatchesCenter (d.T v))
include hmax h hν ht hc

theorem semisimpleConstant_weight :
    P.semisimpleConstant m hK hρ b = -(c₀ / (2 * n)) *
      ((n : ℂ) * (∑' t, G P.linear t) - ∑' t, G (splitPowerTest C P.cover t) t) +
        ∑ a ∈ locallyEllipticParameters p P.linear, ordinaryRegularTerm P.linear μN (traceZeroClass a) := by
  obtain ⟨S,h₀,h₁⟩ := ((P.semisimpleConstant_eq m hK hρ hmax b hν ht hc).and
    (splitPowerWeight_eq α hK hρ hmax m b P.pair ht)).exists
  obtain ⟨e⟩ := nonempty_splitPairOrbitData m S
  rw [h₀ e, h₁ e, P.elliptic_sum_eq (μN := μN) h ht]

include σ in
/-- A common positive normalization gives both semisimple coefficients for every word. -/
theorem semisimple_abel :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ (l : List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ))
        (Q : C.SignedWordPair V hv α d θ s f u l),
      Q.splitSlope m = c₀ / (2 * n) * (2 * (((n : ℂ) - 1) * ((c : ℂ) * Q.abelPeriod μA μK))) ∧
      Q.semisimpleConstant m hK hρ b = -(c₀ / (2 * n)) *
        ((c : ℂ) * Q.abelWeightDifference hK hρ b μA μK) +
        ∑ a ∈ locallyEllipticParameters p Q.linear, ordinaryRegularTerm Q.linear μN (traceZeroClass a) := by
  obtain ⟨c,hc₀,he⟩ := splitOrbital_eq_both_abel C m μA μK
  refine ⟨c,hc₀,fun l Q => ⟨?_,?_⟩⟩
  · rw [Q.splitSlope_eq m h ht, abelPeriod, splitPeriodization_abel]
    simp only [Q.linear_jordan_zero μA μK σ h,tsum_zero,add_zero,Finset.mul_sum]
    have he₀ (t : RegularSplitPair K) : splitOrbitIntegral K m.orbital Q.linear t =
        (c : ℂ) * splitAbelTest K μA μK Q.linear (R t.val) := by
      change _ = (c : ℂ) * splitAbelTransform K μA μK Q.linear (fun _ _ => 1) (R t.val)
      simpa only [splitOrbitIntegral, splitAbelTransform, one_mul] using
        (he t (fun _ => 1) continuous_const).1 Q.linear
    simp only [he₀]
  · have hw : Continuous (W) := Complex.continuous_ofReal.comp (continuous_splitOrbitWeight K hK hρ b)
    have h₀ (t : RegularSplitPair K) : G Q.linear t = (c : ℂ) * Q.ordinaryAbelWeight hK hρ b μA μK t :=
      (he t (W) hw).1 Q.linear
    have h₁ (t : RegularSplitPair K) : G (splitPowerTest C Q.cover t) t =
        (c : ℂ) * Q.coverAbelWeight hK hρ b μA μK t := by
      rw [coverAbelWeight]
      split
      · next hi => exact (he t (W) hw).2 Q.cover hi
      · next hi =>
          have hs : t ∉ splitPowerPairsOver n (coveringClasses C Q.cover) := fun h =>
            hi (mem_splitPowerPairsOver.mp h).1
          simp [weightedSplitOrbitIntegral,splitPowerTest_support t hs]
    rw [Q.semisimpleConstant_weight m hK hρ hmax b h hν ht hc, abelWeightDifference]
    simp only [h₀,h₁,tsum_mul_left]
    ring

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
