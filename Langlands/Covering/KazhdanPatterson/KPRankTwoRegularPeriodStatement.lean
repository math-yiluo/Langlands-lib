import Langlands.Covering.KazhdanPatterson.KPRankTwoRegularWordOrbitStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoSemisimpleAsymptotic

/-! # Truncated periods for regular power support -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial RankTwoMoments Filter
open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
open _root_.AlgebraicGeometry
open scoped Classical _root_.Topology CompactlySupported CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local irreducible] family

/-- The truncation asymptotic for tests with regular power support. The
ordinary split excess appears in the slope and intercept. For the paired
classes the intercept involves only weights at finite places. -/
def KPRankTwoRegularPeriodStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let G := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
  haveI : IsAffine G.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
  haveI : Smooth G.X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
  let H := AdelicGL.determinantNormOne K 2
  haveI : T2Space (↥H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
  let Δ := adelicDeterminantNormOneRational K 2
  ∀ [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)] [SecondCountableTopology (AdelicGL K 2)]
    [LocallyCompactSpace (↥H)] [SecondCountableTopology (↥H)] [MeasurableSpace (↥H)] [BorelSpace (↥H)]
    (P : Subgroup (AdelicGroupPoints K G))
    (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
    (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
    (hmax : IsMaximalCompactSubgroup K G P)
    (μN : Measure (↥H)) [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    (m : CommonCentralizerMeasures Δ (ordinaryDiagonal K) μN) (b : AdelicGroupPoints K G),
    IsCompatible Δ μN Measure.count (ordinaryPeriodMeasure K 1) →
  ∀ (A : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ)
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
    (F : C_c(↥H, ℂ)) (U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)),
    KPRegularOrbitBalance C A f u F U →
    (∀ d ∈ ordinaryClasses K F, IsRegularClass (kpTraceClassPower n d)) →
    (∀ d ∈ coveringClasses C U, IsRegularClass d) →
    kpTraceAntiGenuine ((QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp
      (NormalizedTwoCocycle.Extension.inl C.datum.cocycle)) C.ε U →
  let J := splitQuotientCutoff K hK hρ b
  let c := (splitDegreeFactor K m.rational : ℂ) / (2 * n)
  let L := splitPairsOver (ordinaryClasses K F)
  let D := splitPeriodPairs C F U
  let δ := diagonalMatrixUnits (n := Fin 2) K
  let hx := fun s : D => (regular_splitPower_iff n s.val).mpr ((mem_splitPeriodPairs C F U s.val).mp s.property).1
  let η₀ := fun s => (splitDiagonalMeasures K m s).orbital
  let p := ∑ s ∈ L, splitOrbitIntegral K m.orbital F s
  ∀ᶠ S : Finset (FinitePlace K) in atTop,
    let q := ∑ s ∈ L, ∑ i : NumberField.InfinitePlace K ⊕ S,
      placeSplitOrbitIntegral K hK hρ hmax b m.orbital F (kpJointPlaces S i).swap s
    let t := ∑ s : D, ∑ v : S, orbitWeightDifference C (δ s.val.val) (hx s) (η₀ s.val) F U
      (linearOrbitWeight K hK hρ hmax b (.inl v.val) s.val)
    Tendsto (fun r : ℝ => ordinaryDiagonalPeriod F (J r) - n * C.coveringPeriod U (J r) -
      (r : ℂ) * (c * (2 * ((n : ℂ) - 1) * p))) atTop (𝓝 (-c * (((n : ℂ) - 1) * q + t)))

end Langlands.KazhdanPatterson
