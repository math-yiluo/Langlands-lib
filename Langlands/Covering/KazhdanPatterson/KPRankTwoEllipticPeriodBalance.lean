import Langlands.Covering.KazhdanPatterson.KPRankTwoEllipticPowerMultiplicity
import Langlands.Covering.KazhdanPatterson.KPRankTwoEllipticPeriodDifference
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPeriodBalance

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
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
local notation "Y" => LeftQuotient Δ
local notation "P" => kpTraceClassPower (K := K) (r := 2) n
local notation "E" => IsRegularEllipticPower (F := K) n
local notation "G" => coveringClasses C
local notation "O" => rationalClassPeriod Δ R ν₀

section Balance
variable (C) (F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ))
    (U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ))
    (A : Set (LeftQuotient (adelicDeterminantNormOneRational K 2)))

/-- Root classes whose powers are regular elliptic and which can occur
on at least one side of the comparison. -/
def ellipticPeriodRoots : Finset (ConjClasses X) :=
  ((ordinaryClasses K F).filter fun d => E (P d)) ∪ ellipticRootsOver hζ (G U)

/-- Ordinary classes left after removing the split classes with distinct
entries and the roots of regular elliptic powers. -/
def ordinaryRemainderPeriod (n : ℕ) : ℂ :=
  ∑ d ∈ ordinaryClasses K F with d ∉ Set.range splitPairClass ∧
    ¬ IsRegularEllipticPower n (kpTraceClassPower n d), O F A d

/-- Covering classes left after removing both kinds of regular powers. -/
def coverRemainderPeriod : ℂ :=
  ∑ c ∈ G U with ¬ IsRegularSplitPower n c ∧ ¬ E c, coveringClassPeriod C U A c

/-- The elliptic contribution on a common finite set of root classes. -/
def ellipticPeriodBalance : ℂ :=
  ∑ d ∈ ellipticPeriodRoots C F U, (O F A d - coveringClassPeriod C U A (P d))

theorem rationalClassPeriod_eq_zero {d : ConjClasses X} (hd : d ∉ ordinaryClasses K F) :
    O F A d = 0 := by
  have hz : d ∉ rationalClassSupport R F := fun h => hd
    ((finite_ordinaryClassSupport K F).mem_toFinset.mpr h)
  unfold rationalClassPeriod
  simp only [rationalClassKernel_eq_zero Δ R F hz, integral_zero]

theorem ellipticPeriodBalance_eq :
    ellipticPeriodBalance C F U A =
      (∑ d ∈ ordinaryClasses K F with E (P d), O F A d) -
      n * ∑ c ∈ G U with E c, coveringClassPeriod C U A c := by
  unfold ellipticPeriodBalance ellipticPeriodRoots
  rw [Finset.sum_sub_distrib, ← sum_ellipticRootsOver hζ (G U) (coveringClassPeriod C U A)]
  congr 1
  · refine (Finset.sum_subset Finset.subset_union_left ?_).symm
    intro d hd hn
    have hd' := (mem_ellipticRootsOver hζ).mp ((Finset.mem_union.mp hd).resolve_left hn)
    exact rationalClassPeriod_eq_zero F A (fun h => hn (Finset.mem_filter.mpr ⟨h,hd'.1⟩))
  · refine (Finset.sum_subset Finset.subset_union_right ?_).symm
    intro d hd hn
    have hd' := Finset.mem_filter.mp ((Finset.mem_union.mp hd).resolve_right hn)
    exact coveringClassPeriod_eq_zero C U A (c := P d)
      (fun h => hn ((mem_ellipticRootsOver hζ).mpr ⟨hd'.2,h⟩))

private theorem separate {ι : Type} (L : Finset ι) (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q]
    (h : ∀ i, q i → p i) (f : ι → ℂ) :
    (∑ i ∈ L with p i, f i) = (∑ i ∈ L with p i ∧ ¬ q i, f i) +
      ∑ i ∈ L with q i, f i := by
  have he : (L.filter p).filter q = L.filter q := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hi,_⟩,hq⟩ => ⟨hi,hq⟩,fun ⟨hi,hq⟩ => ⟨⟨hi,h i hq⟩,hq⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not (L.filter p) q f, he, Finset.filter_filter, add_comm]

/-- Exact separation of the elliptic balance from the two outside terms
of the split comparison. -/
theorem outsideSplit_balance :
    outsideSplitIntegral K ν₀ F A - n * outsideCoverPowerPeriod C U A =
      ordinaryRemainderPeriod F A n - n * coverRemainderPeriod C U A +
        ellipticPeriodBalance C F U A := by
  have ho := separate (ordinaryClasses K F) (fun d => d ∉ Set.range splitPairClass)
    (fun d => E (P d)) (fun _ h => h.not_split_root) (O F A)
  have hu := separate (G U) (fun c => ¬ IsRegularSplitPower n c) (E)
    (fun _ h => h.not_split) (coveringClassPeriod C U A)
  rw [ellipticPeriodBalance_eq]
  change (∑ d ∈ ordinaryClasses K F with d ∉ Set.range splitPairClass, O F A d) -
    n * outsideCoverPowerPeriod C U A = _
  unfold outsideCoverPowerPeriod ordinaryRemainderPeriod coverRemainderPeriod
  erw [ho,hu]
  ring

end Balance

variable [MeasurableSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ)
variable [BorelSpace ℝ≥0ˣ] [IsLocallyFiniteMeasure α]
variable {T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he}
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (KTheory.placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ)}
    {U : C_c(C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum, ℂ)}
open scoped _root_.Topology
variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)]
  [SecondCountableTopology (AdelicGL K 2)]
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]

/-- The full regular elliptic power contribution tends to zero along compact exhaustion. -/
theorem tendsto_ellipticPeriodBalance (hν : IsCompatible Δ μN Measure.count ν₀)
    (h : kpJointSplitPair α T a f u F U) (hT : ∀ v, MatchesSplitScalar (T v))
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set (LeftQuotient Δ)}
    (hc : ∀ i, IsCompact (B i)) (he : ∀ q, ∀ᶠ i in l, q ∈ B i) :
    Tendsto (fun i => ellipticPeriodBalance C F U (B i)) l (𝓝 0) := by
  have ht (d : ConjClasses X) (hd : d ∈ ellipticPeriodRoots C F U) :
      Tendsto (fun i => O F (B i) d - coveringClassPeriod C U (B i) (P d)) l (𝓝 0) := by
    have hp : E (P d) := (Finset.mem_union.mp hd).elim
      (fun h => (Finset.mem_filter.mp h).2) (fun h => ((mem_ellipticRootsOver hζ).mp h).1)
    obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
    exact tendsto_ellipticPeriodDifference α hν h hT hc he x ((isRegularEllipticPower_iff x).mp hp)
  have hl := tendsto_finsetSum (ellipticPeriodRoots C F U) ht
  rw [Finset.sum_const_zero] at hl
  exact hl

end Langlands.KazhdanPatterson.RankTwoMoments
