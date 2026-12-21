import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanClasses
import Langlands.Covering.KazhdanPatterson.KPRankTwoScalarPeriods
import Langlands.Covering.KazhdanPatterson.KPRankTwoSemisimpleAsymptotic

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
open Filter
open scoped _root_.Topology CompactlySupported

section Indices
variable {K : Type} [Field K] [CharZero K]
local notation "D" => ConjClasses (RationalGL K 2)

/-- Repeated eigenvalues of nonscalar singular classes in a finite set. -/
def jordanIndices (L : Finset D) : Finset Kˣ :=
  L.preimage jordanClass jordanClass_injective.injOn

theorem mem_jordanIndices {a : Kˣ} {L : Finset D} : a ∈ jordanIndices L ↔ jordanClass a ∈ L :=
  Finset.mem_preimage

theorem sum_nonscalarSingularClasses (L : Finset D) (f : D → ℂ) :
    ∑ d ∈ nonscalarSingularClasses L, f d = ∑ a ∈ jordanIndices L, f (jordanClass a) := by
  symm
  refine Finset.sum_bij (fun a _ => jordanClass a) (fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨mem_jordanIndices.mp ha,jordanClass_singular a⟩,jordanClass_not_scalar a⟩)
    (fun _ _ _ _ h => jordanClass_injective h) ?_ (fun _ _ => rfl)
  intro d hd
  obtain ⟨hd,hn⟩ := Finset.mem_filter.mp hd
  obtain ⟨hd,hs⟩ := Finset.mem_filter.mp hd
  obtain ⟨a,rfl⟩ := exists_jordanClass hs hn
  exact ⟨a,mem_jordanIndices.mpr hd,rfl⟩

end Indices

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "δ" => diagonalMatrixUnits (n := Fin 2) K
variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
attribute [local irreducible] family
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
open _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj
private local instance : IsAffine (GLG).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (GLG).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
variable {P : Subgroup (AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family K 2).i (family K 2).ν ∅) P)
  (hρ : Function.Bijective (restrictToTorus K (family K 2).i (family K 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)) P)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
local notation "W" => placeSplitOrbitIntegral K hK hρ hmax
local notation "J" => splitQuotientCutoff K hK hρ
variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}
    {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
local notation "P₀" => RegularSplitPair K
local notation "L" => splitPairsOver (ordinaryClasses K F)

local notation "R" => kpTraceNormOneEmbedding K 2
local notation "O" => rationalClassPeriod Δ R ν₀
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2

variable (F) in
/-- The nonscalar singular part of the ordinary period, indexed by the repeated eigenvalue. -/
def ordinaryJordanPeriod (A : Set (LeftQuotient Δ)) : ℂ :=
  ∑ a ∈ jordanIndices (ordinaryClasses K F), O F A (jordanClass a)

variable (C U) in
/-- The nonscalar singular part of the covering period, indexed by the repeated eigenvalue. -/
def coverJordanPeriod (A : Set (LeftQuotient Δ)) : ℂ :=
  ∑ a ∈ jordanIndices (coveringClasses C U), coveringClassPeriod C U A (jordanClass a)

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] in
theorem ordinarySingularPeriod_eq (A : Set (LeftQuotient Δ)) :
    ordinarySingularPeriod F A = ordinaryScalarPeriod F A + ordinaryJordanPeriod F A := by
  rw [ordinarySingularPeriod, sum_singularClasses, sum_nonscalarSingularClasses]
  rfl

omit [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] in
theorem coverSingularPeriod_eq (A : Set (LeftQuotient Δ)) :
    coverSingularPeriod C U A = coverScalarPeriod C U A + coverJordanPeriod C U A := by
  rw [coverSingularPeriod, sum_singularClasses, sum_nonscalarSingularClasses]
  rfl

variable (C F U) in
/-- The period comparison after removal of the nonsemisimple classes alone. -/
def periodDifferenceWithoutJordan (A : Set (LeftQuotient Δ)) : ℂ :=
  ordinaryDiagonalPeriod F A - n * C.coveringPeriod U A -
    (ordinaryJordanPeriod F A - n * coverJordanPeriod C U A)

variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)]
  [SecondCountableTopology (AdelicGL K 2)]
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
  (m : CommonCentralizerMeasures (adelicDeterminantNormOneRational K 2) (ordinaryDiagonal K) μN)
local notation "η₀" => fun s => (splitDiagonalMeasures K m s).orbital
local notation "c₀" => (splitDegreeFactor K m.rational : ℂ)
local notation "E" => fun S : Finset (FinitePlace K) =>
  ∀ s : P₀, OrbitEvaluationData S (δ s.val) ((η₀) s)
variable (b : AdelicGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)))
variable (hν : IsCompatible (adelicDeterminantNormOneRational K 2) μN Measure.count (ordinaryPeriodMeasure K 1))
include hν

/-- Central matching cancels the scalar terms in the limit, leaving the affine
asymptotic of the regular semisimple comparison unchanged. -/
theorem tendsto_periodDifferenceWithoutJordan (h : kpJointSplitPair α T a f u F U)
    (hT : ∀ v, MatchesSplitScalar (T v)) (hs : kpJointFiniteSchwartz C f u)
    (V : Finset (FinitePlace K))
    (hv : ∀ v : {v // v ∉ V}, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hc : ∀ v, MatchesCenter (T v)) :
    ∀ᶠ S : Finset (FinitePlace K) in atTop, ∀ e : (E) S,
      Tendsto (fun r : ℝ => periodDifferenceWithoutJordan C F U (J b r) - (r : ℂ) *
        (c₀ / (2 * n) * (2 * splitExcess n L (splitOrbitIntegral K m.orbital F)))) atTop
        (𝓝 (-(c₀ / (2 * n)) *
          (splitExcess n L (fun s => ∑ i : I ⊕ S, W b m.orbital F (kpJointPlaces S i).swap s) +
            splitLocalDifferences α hK hρ hmax T a f u F U m b e) +
          ∑ d ∈ ellipticSingularRoots F n, ordinaryRegularTerm F μN d)) := by
  have hu : kpTraceAntiGenuine ((QuotientGroup.mk' (kpSplitCentreLift C.datum)).comp
      (NormalizedTwoCocycle.Extension.inl C.datum.cocycle)) C.ε U := by
    rw [h.2.2.2]
    exact h.2.1.antiGenuine T _
  have hz := tendsto_scalarPeriodDifference C F U (fun x => by
    have hx := h.scalar_value hs V hv hc x
    rw [← map_pow] at hx
    exact hx) hu hν.right_invariant (isCompact_splitQuotientCutoff K hK hρ b)
      (eventually_mem_splitQuotientCutoff K hK hρ b)
  filter_upwards [tendsto_semisimplePeriodDifference α hK hρ hmax m b hν h hT] with S hS
  intro e
  have ht := (hS e).add hz
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  dsimp only [semisimplePeriodDifference,periodDifferenceWithoutJordan]
  rw [ordinarySingularPeriod_eq, coverSingularPeriod_eq]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
