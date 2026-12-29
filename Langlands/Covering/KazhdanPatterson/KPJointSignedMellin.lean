import Langlands.Covering.KazhdanPatterson.KPJointSignedAbel
import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinRemainder

/-! # The signed Jordan discrepancy and its exceptional Mellin term -/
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
    (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
local notation "J" => splitQuotientCutoff K hK hρ b
open Langlands.Global.NormOneIdeleClass
private local instance : MeasurableSpace (InfiniteCompletion K p.place) := borel _
private local instance : BorelSpace (InfiniteCompletion K p.place) := ⟨rfl⟩
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
    (mJ : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (jordanCentralizer K) μN)
    [MeasurableSpace (Ideles K)] [BorelSpace (Ideles K)]
    (μI : Measure (Ideles K)) [μI.IsHaarMeasure]
    (μK : Measure (↥(jordanCompact K))) [μK.IsHaarMeasure]
    (σ : Measure (InfiniteCompletion K p.place)) [σ.IsAddHaarMeasure]
    (ρ : Measure (Adeles K)) [ρ.IsAddHaarMeasure]
local notation "Λ" => jordanPrimitiveMass μK p.place σ ρ
local notation "Words" => List ({v : FinitePlace K // v ∉ V} × ℕ × ℤ)
local notation "ι" => (QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp (inl C.datum.cocycle)

/-- Signed sum of the additive primitives over the ordinary classes and
those good covering classes whose scalar is a global power. -/
def jordanMass : ℂ :=
  (∑ a ∈ jordanIndices (ordinaryClasses K P.linear), Λ (ordinaryJordanAdeleTest K P.linear a)) -
    n * (∑ a ∈ goodJordanIndices C P.cover with (∃ x : Kˣ, x ^ n = a), Λ (coverJordanAdeleTest C P.cover a))

variable [IsLocallyFiniteMeasure α]
    (h : let t := s.tests K (factors p)
         placeMass p θ (unitaryLaw p) t.1 + s.coeff * placeMass p θ (unitaryLaw p) t.2 = 0)
    (hd : HasRadialModel (d.T p.place)) (hu : d.D.HasUnitaryTriangles)
    {R : Set (Adeles K)} (hR : IsAddFundamentalDomain (principalAdeles K) R ρ) (hvol : ρ R = 1)
include hν mJ h hd hu hR hvol

/-- The two constants can be fixed before choosing the word or its compact tests. -/
theorem exists_jordan_mellin :
    ∃ c e : ℂ, ∀ (l : Words) (Q : C.SignedWordPair V hv α d θ s f u l),
      Tendsto (fun r => Q.jordan (J r) + (n : ℂ) * (e * jordanMellinRemainder C μI μK p.place Q.cover r))
        atTop (𝓝 (c * Q.jordanMass μK σ ρ)) := by
  obtain ⟨c,e,ho,hc⟩ := exists_jordanPeriodMellinLimits C hK hρ b hν mJ μI μK p.place σ ρ hR hvol
  refine ⟨c,e,fun l Q => ?_⟩
  have ha : kpTraceAntiGenuine ι C.ε Q.cover := by
    rw [Q.pair.2.2.2]
    exact Q.pair.2.1.antiGenuine d.T _
  have hl := ho Q.linear (Q.linear_jordanCancellation σ h)
  have ht := hc Q.cover ha (Q.cover_jordanCancellation σ h hd hu)
  unfold jordanMass
  rw [mul_sub, mul_left_comm c (n : ℂ)]
  refine (hl.sub (ht.const_mul (n : ℂ))).congr' (Eventually.of_forall fun r => ?_)
  dsimp only [jordan]
  ring

variable (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) L)
    (ht : ∀ v, MatchesSplitScalar (d.T v)) (hc : ∀ v, MatchesCenter (d.T v))
include hmax ht hc

/-- Affine asymptotics for the full geometric discrepancy with its exceptional
Mellin contribution moved to the left. -/
theorem exists_period_mellin :
    ∃ c e : ℂ, ∀ (l : Words) (Q : C.SignedWordPair V hv α d θ s f u l),
      Tendsto (fun r : ℝ =>
        C.signedPeriodDifference V hv α d θ s (J) f u r l -
          (r : ℂ) * (jointMomentScale V l * Q.splitSlope m) +
          jointMomentScale V l * (n * (e * jordanMellinRemainder C μI μK p.place Q.cover r)))
        atTop (𝓝 (jointMomentScale V l * (Q.semisimpleConstant m hK hρ b + c * Q.jordanMass μK σ ρ))) := by
  obtain ⟨c,e,hj⟩ := exists_jordan_mellin (V := V) (hv := hv) (f := f) (u := u)
    (α := α) (d := d) (θ := θ) (s := s)
    hK hρ b hν mJ μI μK σ ρ h hd hu hR hvol
  refine ⟨c,e,fun l Q => ?_⟩
  have hs := Q.tendsto_semisimpleConstant m hK hρ hmax b hν ht hc
  refine ((hs.add (hj l Q)).const_mul (jointMomentScale V l)).congr' (Eventually.of_forall fun r => ?_)
  dsimp only
  erw [Q.period_eq (J) r]
  unfold jordan
  ring

include μI in
theorem exists_period_of_nonexceptional (hn : n ≠ 2 ∨ ¬ p.place.IsReal) :
    ∃ c : ℂ, ∀ (l : Words) (Q : C.SignedWordPair V hv α d θ s f u l),
      Tendsto (fun r : ℝ =>
        C.signedPeriodDifference V hv α d θ s (J) f u r l -
          (r : ℂ) * (jointMomentScale V l * Q.splitSlope m))
        atTop (𝓝 (jointMomentScale V l * (Q.semisimpleConstant m hK hρ b + c * Q.jordanMass μK σ ρ))) := by
  obtain ⟨c,e,hj⟩ := exists_period_mellin (V := V) (hv := hv) (f := f) (u := u)
    (α := α) (d := d) (θ := θ) (s := s)
    m hK hρ b hν mJ μI μK σ ρ h hd hu hR hvol hmax ht hc
  refine ⟨c,fun l Q => ?_⟩
  simpa only [jordanMellinRemainder_zero C μI μK p.place hn, mul_zero, add_zero] using hj l Q

end SignedWordPair
end Langlands.KazhdanPatterson.KPTraceCoverData
