import Langlands.Covering.KazhdanPatterson.KPRankTwoClassExhaustion
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitClassDifference
import Langlands.Covering.KazhdanPatterson.KPTraceGeometricSum
import Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
import Langlands.TraceFormula.AdelicRegularCentralizerCompact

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
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 350000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "D" => C.datum
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D

open Filter
open scoped CompactlySupported
variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}
    {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
open scoped _root_.Topology

variable (C) in
/-- The ordinary class period at a root minus the covering class period at its power. -/
def ellipticPeriodDifference (F : C_c(↥H, ℂ)) (U : C_c(M, ℂ))
    (A : Set (LeftQuotient Δ)) (x : X) : ℂ :=
  rationalClassPeriod Δ R ν₀ F A (ConjClasses.mk x) -
    coveringClassPeriod C U A (ConjClasses.mk (x ^ n))

variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)]
  [SecondCountableTopology (AdelicGL K 2)]
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2

/-- For a regular elliptic power the matched class periods have difference tending
to zero along any countably generated exhaustion by compact windows. -/
theorem tendsto_ellipticPeriodDifference (hν : IsCompatible Δ μN Measure.count ν₀)
    (h : kpJointSplitPair α T a f u F U) (hT : ∀ v, MatchesSplitScalar (T v))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set (LeftQuotient Δ)}
    (hc : ∀ i, IsCompact (B i)) (he : ∀ q, ∀ᶠ i in l, q ∈ B i)
    (x : X) (hx : IsRegularElliptic (x ^ n)) :
    Tendsto (fun i => ellipticPeriodDifference C F U (B i) x) l (𝓝 0) := by
  have hxe := kpTrace_elliptic_of_power x hx
  obtain ⟨d⟩ := kpTrace_linear_measures μN x hxe.1
  have hcpt := adelicRegularCentralizerCompactQuotient K 2 x hxe.2 hxe.1
  have hclosed := isClosed_normOneRationalConjugacyOrbit K 2 (by decide) x hxe.1 (R x) rfl
  let E := powerOrbitExtension C x hx.1 U
  have ht (g : C_c(↥H, ℂ)) := tendsto_rationalClassPeriod kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range hν hc he g x hcpt hclosed d
  obtain ⟨S,hS⟩ := splitPowerComparison_of_pair α h hT x hx.1
  obtain ⟨e⟩ := nonempty_orbitEvaluationData S hxe.1 d
  have heq : d.term F = d.term E := by
    unfold TwistedGeometricMeasures.term twistedOrbitalIntegral
    exact congrArg (_ * ·) (SplitPowerComparison.integral_eq α (hS S (by rfl)) e)
  have hlim := (ht F).sub (ht E)
  rw [heq, sub_self] at hlim
  refine hlim.congr' (Eventually.of_forall fun i => ?_)
  exact congrArg (rationalClassPeriod Δ R ν₀ F (B i) (ConjClasses.mk x) - ·)
    (coveringClassPeriod_eq_ordinary C x hx.1 U (B i)).symm

end Langlands.KazhdanPatterson.RankTwoMoments
