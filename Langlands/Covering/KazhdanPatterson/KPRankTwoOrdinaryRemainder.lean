import Langlands.Covering.KazhdanPatterson.KPRankTwoRemainderClasses
import Langlands.Covering.KazhdanPatterson.KPRankTwoEllipticPeriodBalance
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalStarValue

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
variable {K : Type} [Field K] [NumberField K]
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
open Filter
open scoped CompactlySupported
private local instance : T2Space (H) := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space
local notation "ν₀" => ordinaryPeriodMeasure K 1
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K 2
local notation "O" => rationalClassPeriod Δ R ν₀
variable (F : C_c(↥(AdelicGL.determinantNormOne K 2), ℂ))
    (A : Set (LeftQuotient (adelicDeterminantNormOneRational K 2)))

/-- Ordinary class periods of the scalar and nonsemisimple classes. -/
def ordinarySingularPeriod : ℂ :=
  ∑ d ∈ singularClasses (ordinaryClasses K F), O F A d

/-- Regular nonsplit classes on the ordinary side whose powers are singular. -/
def ellipticSingularRoots (n : ℕ) : Finset (ConjClasses X) :=
  (ordinaryClasses K F).filter fun d => IsRegularClass d ∧ d ∉ Set.range splitPairClass ∧
    ¬ IsRegularClass (kpTraceClassPower n d)

omit [NumberField K] in
theorem singularClass_power {d : ConjClasses X} (hd : ¬ IsRegularClass d) (n : ℕ) :
    ¬ IsRegularClass (kpTraceClassPower n d) := by
  obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
  exact fun h => hd ((isRegularClass_mk x).mpr
    (rankTwo_regular_of_power ((isRegularClass_mk (x ^ n)).mp h)))

theorem ordinaryRemainderPeriod_eq (n : ℕ) :
    ordinaryRemainderPeriod F A n = ordinarySingularPeriod F A +
      ∑ d ∈ ellipticSingularRoots F n, O F A d := by
  let L := (ordinaryClasses K F).filter fun d => d ∉ Set.range splitPairClass ∧
    ¬ IsRegularEllipticPower n (kpTraceClassPower n d)
  have hs : L.filter (fun d => ¬ IsRegularClass d) = singularClasses (ordinaryClasses K F) := by
    ext d
    simp only [L, singularClasses, Finset.mem_filter, ordinaryRemainder_iff]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_,singularClass_power h.2 n⟩,h.2⟩⟩
    rintro ⟨s,rfl⟩
    exact h.2 (isRegularClass_split s)
  have hr : L.filter IsRegularClass = ellipticSingularRoots F n := by
    ext d
    simp only [L, ellipticSingularRoots, Finset.mem_filter, ordinaryRemainder_iff]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not L IsRegularClass (O F A)
  rw [hs,hr,add_comm] at h
  exact h.symm

open scoped _root_.Topology
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
variable [MeasurableSpace (AdelicGL.determinantNormOne K 2)]
  [BorelSpace (AdelicGL.determinantNormOne K 2)]
  {μN : Measure (AdelicGL.determinantNormOne K 2)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]

/-- The ordinary geometric term at a chosen representative of a regular class,
extended by zero on singular classes. -/
def ordinaryRegularTerm (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (d : ConjClasses X) : ℂ :=
  if h : IsRegularClass d then
    (Classical.choice (kpTrace_linear_measures μ h.choose h.choose_spec.1)).term F
  else 0

theorem tendsto_ordinaryRegularTerm (hν : IsCompatible Δ μN Measure.count ν₀)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set (LeftQuotient Δ)}
    (hc : ∀ i, IsCompact (B i)) (he : ∀ q, ∀ᶠ i in l, q ∈ B i)
    {d : ConjClasses X} (hd : IsRegularClass d) (hs : d ∉ Set.range splitPairClass) :
    Tendsto (fun i => O F (B i) d) l (𝓝 (ordinaryRegularTerm F μN d)) := by
  let x := hd.choose
  have hx : IsRegularSemisimple x := hd.choose_spec.1
  have hxd : ConjClasses.mk x = d := hd.choose_spec.2
  have hxe := regular_elliptic_of_not_split x hx (by rwa [hxd])
  have hcpt := adelicRegularCentralizerCompactQuotient K 2 x hxe.2 hx
  have hclosed := isClosed_normOneRationalConjugacyOrbit K 2 (by decide) x hx (R x) rfl
  have ht := tendsto_rationalClassPeriod kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range hν hc he F x hcpt hclosed
    (Classical.choice (kpTrace_linear_measures μN x hx))
  rw [hxd] at ht
  rw [ordinaryRegularTerm,dite_eq_left hd]
  exact ht

/-- After subtracting the singular classes, the ordinary remainder converges
along compact exhaustion to the geometric terms at elliptic roots of singular powers. -/
theorem tendsto_ordinaryRemainderPeriod_sub_singular (n : ℕ)
    (hν : IsCompatible Δ μN Measure.count ν₀)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {B : ι → Set (LeftQuotient Δ)}
    (hc : ∀ i, IsCompact (B i)) (he : ∀ q, ∀ᶠ i in l, q ∈ B i) :
    Tendsto (fun i => ordinaryRemainderPeriod F (B i) n - ordinarySingularPeriod F (B i)) l
      (𝓝 (∑ d ∈ ellipticSingularRoots F n, ordinaryRegularTerm F μN d)) := by
  simp only [ordinaryRemainderPeriod_eq, add_sub_cancel_left]
  apply tendsto_finsetSum
  intro d hd
  have h := (Finset.mem_filter.mp hd).2
  exact tendsto_ordinaryRegularTerm F hν hc he h.1 h.2.1

end Langlands.KazhdanPatterson.RankTwoMoments
