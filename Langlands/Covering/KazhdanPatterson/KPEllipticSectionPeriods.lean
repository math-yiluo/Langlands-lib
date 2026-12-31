import Langlands.Covering.KazhdanPatterson.KPEllipticPeriodComparison
import Langlands.Covering.KazhdanPatterson.KPSectionTensorTrace
import Langlands.Covering.KazhdanPatterson.KPSplitPowerIntegral

/-! # The regular elliptic comparison for split averages of tensor tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open _root_.MeasureTheory
open scoped CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson
open RankTwoMoments Filter
open GeneralLinear (scalar)
open scoped _root_.Topology
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
private local instance : LocallyCompactSpace ℝ≥0ˣ := by
  let : LocallyCompactSpace { a : ℝ // 0 < a } := (isOpen_Ioi (a := (0 : ℝ))).locallyCompactSpace
  exact (Nonneg.unitsHomeomorphPos ℝ).isOpenEmbedding.locallyCompactSpace

/-- The number of rational roots cancels the split Haar factor. -/
theorem kpSectionSplitScale_cancel (n : ℕ) [NeZero n] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] :
    (n : ℂ) * kpSectionSplitScale n α = 1 := by
  obtain ⟨S,hS,hs⟩ := exists_compact_mem_nhds (1 : ℝ≥0ˣ)
  let f := S.indicator (fun _ => (1 : ℂ))
  have hn : (∫ t, f t ∂α) ≠ 0 := by
    dsimp only [f]
    rw [integral_indicator_const _ hS.measurableSet, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
      ⟨(α.measure_pos_of_mem_nhds hs).ne', hS.measure_lt_top.ne⟩)
  apply mul_right_cancel₀ hn
  rw [mul_assoc, one_mul, ← kpSection_integral_pow]
  simpa only [Complex.real_smul, Complex.ofReal_natCast] using
    (kpSplitIntegral_eq_pow α (NeZero.pos n) f).symm

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Y" => LeftQuotient Δ
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
private local instance : T2Space (N) := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete K (r+1)
private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩
local notation "R" => kpTraceNormOneEmbedding K (r+1)
local notation "X₀" => RationalGL K (r+1)
open NormalizedTwoCocycle.Extension (inl projection)
local notation "ν₀" => ordinaryPeriodMeasure K r
local notation "O" => rationalClassPeriod Δ R ν₀
variable [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
    [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
    {ι : Type*} {l : Filter ι}
    {B : ι → Set (LeftQuotient (adelicDeterminantNormOneRational K (r+1)))}
    (hex : ∀ A : Set (↥(AdelicGL.determinantNormOne K (r+1))), IsCompact A →
      ∀ᶠ i in l, ∀ g ∈ A, leftQuotientMap (adelicDeterminantNormOneRational K (r+1)) g ∈ B i)
variable [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
    [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
    {m : Measure (AdelicGL.determinantNormOne K (r+1))} [m.IsHaarMeasure] [m.IsMulRightInvariant]
attribute [local instance] BaseChange.leftQuotientMeasurableSpace
variable (hν : IsCompatible (adelicDeterminantNormOneRational K (r+1)) m Measure.count
      (ordinaryPeriodMeasure K r)) (hc : ∀ i, IsCompact (B i))
    [l.IsCountablyGenerated] [l.NeBot]
include hex hν hc
local notation "hr" => Nat.succ_pos r

/-- For a single root, stabilization identifies the section relation with an
eventual identity of class periods on the two quotients. -/
theorem KPSectionOrbitRelation.eventually_period (F : C_c(↥N, ℂ)) (U : C_c(M, ℂ))
    (z : ℂ) (x : X₀) (hp : IsRegularElliptic (x ^ n))
    (h : KPSectionOrbitRelation C hr m F U z x hp) :
    ∀ᶠ i in l, O F (B i) (ConjClasses.mk x) =
      z * coveringClassPeriod C U (B i) (ConjClasses.mk (x ^ n)) := by
  have hx := kpTrace_elliptic_of_power x hp
  obtain ⟨d⟩ := kpTrace_linear_measures m x hx.1
  filter_upwards [kpElliptic_period_stable hex hν hc F x hx d,
    kpElliptic_period_stable hex hν hc (powerOrbitExtension C x hp.1 U) x hx d] with i hi hi'
  have he : coveringClassPeriod C U (B i) (ConjClasses.mk (x ^ n)) =
      d.term (powerOrbitExtension C x hp.1 U) :=
    (coveringClassPeriod_eq_ordinary C x hp.1 U (B i)).trans hi'
  rw [hi,he]
  unfold TwistedGeometricMeasures.term twistedOrbitalIntegral
  rw [powerOrbitExtension_spec, mul_left_comm z]
  exact congrArg (fun t : ℂ => ((d.rational Set.univ).toReal : ℂ) * t) (h d)

/-- Recover the summed orbital identity from separate section relations by
comparing the stabilized periods before cancelling the common covolume. -/
theorem kpRootOrbitalSum.of_section (F : C_c(↥N, ℂ)) (U : C_c(M, ℂ)) (z : ℂ)
    (hm : ∀ x : X₀, ∀ hp : IsRegularElliptic (x ^ n), KPSectionOrbitRelation C hr m F U z x hp)
    (x : X₀) (hp : IsRegularElliptic (x ^ n))
    (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) m) :
    kpRootOrbitalSum n F x d = ((n : ℂ) * z) * orbitalIntegral (R x) d.orbital
      (powerOrbitExtension C x hp.1 U) := by
  have hx := kpTrace_elliptic_of_power x hp
  let : CompactSpace (LeftQuotient ((Δ).subgroupOf (twistedCentralizer (MonoidHom.id _) (R x)))) :=
    adelicRegularCentralizerCompactQuotient K (r+1) x hx.2 hx.1
  let := d.rational_compatible.regular
  have hn : ((d.rational Set.univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ENNReal.toReal_ne_zero.mpr ⟨Measure.measure_univ_ne_zero.mpr d.rational_compatible.nonzero,
      isCompact_univ.measure_lt_top.ne⟩)
  have ht (a : rootsOfUnity n K) : orbitalIntegral (R x) d.orbital (kpRationalScalarTest a.val F) =
      z * orbitalIntegral (R x) d.orbital (powerOrbitExtension C x hp.1 U) := by
    have ha : (scalar a.val * x) ^ n = x ^ n := by
      have h : Commute (scalar a.val) x := Matrix.GeneralLinearGroup.scalar_commute _ _
      rw [h.mul_pow, ← map_pow, (mem_rootsOfUnity ..).mp a.property, map_one, one_mul]
    have h' : IsRegularElliptic ((scalar a.val * x) ^ n) := ha.symm ▸ hp
    obtain ⟨i,hi,hf,hu⟩ := (Eventually.and
      (KPSectionOrbitRelation.eventually_period C hex hν hc F U z _ h' (hm _ h'))
      ((kpElliptic_period_stable hex hν hc (kpRationalScalarTest a.val F) x hx d).and
        (kpElliptic_period_stable hex hν hc (powerOrbitExtension C x hp.1 U) x hx d))).exists
    have he : coveringClassPeriod C U (B i) (ConjClasses.mk (x ^ n)) =
        d.term (powerOrbitExtension C x hp.1 U) :=
      (coveringClassPeriod_eq_ordinary C x hp.1 U (B i)).trans hu
    rw [ha, kpRationalScalarTest.period, hf, he, TwistedGeometricMeasures.term,
      TwistedGeometricMeasures.term, mul_left_comm z] at hi
    exact mul_left_cancel₀ hn hi
  have hcard : Nat.card (rootsOfUnity n K) = n := by
    obtain ⟨ζ,hζ⟩ := hζ
    exact (isPrimitiveRoot_of_mem_primitiveRoots hζ).card_rootsOfUnity
  let := Fintype.ofFinite (rootsOfUnity n K)
  rw [kpRootOrbitalSum, tsum_congr ht, tsum_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcard, nsmul_eq_mul, mul_assoc]

omit hex hν hc
open GlobalClassFieldTheory.Reciprocity NumberField IsDedekindDomain
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj (hr).ne' hA
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
variable {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
    {u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ}
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (h : KPSectionTensorPair C f u)

/-- Ordinary split average of a tensor pair, with unit normalization. -/
def KPSectionTensorPair.linearWindowTest : C_c(↥N, ℂ) :=
  let a := kpTraceNormalizedSplit_test (kpTraceNormSplit (hr).ne').symm α 1 h.1 h.2.1
  ⟨⟨kpTraceAdelicLinearTest (hr).ne' n α 1 f, a.1⟩,a.2⟩

/-- Covering split average of a tensor pair, with unit normalization. -/
def KPSectionTensorPair.coverWindowTest : C_c(M, ℂ) :=
  let a := kpTraceNormalizedSplit_test (kpTraceCoverSplit D C.levels C.proj (hr).ne' hA)
    α 1 h.2.2.1 h.2.2.2.1
  ⟨⟨kpTraceAdelicCoverTest D C.levels C.proj (hr).ne' hA α 1 u, a.1⟩,a.2⟩

local notation "F" => KPSectionTensorPair.linearWindowTest C α h
local notation "U" => KPSectionTensorPair.coverWindowTest C α h
local notation "S" => finite_rationalClassSupport R (N).subtype continuous_subtype_val (fun _ => rfl) F
variable [T2Space (AdelicGL K (r+1))] [LocallyCompactSpace (AdelicGL K (r+1))]
    [SecondCountableTopology (AdelicGL K (r+1))]
include hex hν hc

/-- Local matching on all split slices implies equality of the regular
elliptic periods on sufficiently large windows. No support restriction to
the elliptic set is needed. -/
theorem KPSectionTensorPair.elliptic_periods (hrank : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (hf : ∀ v, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v)))
    (hi : ∀ x : X₀, IsRegularElliptic (x ^ n) → ∃ a, kpTraceStarFamily C x a ∧
      ∀ t (v : NumberField.InfinitePlace K), kpTracePlaceMatch D (.inr v) x
        (kpTraceStarCoordinate C x (.inr v) (a (.inr v)))
        (kpSectionLinearSlice (.inr v) t (f (.inr v))) (kpSectionCoverSlice C (.inr v) t (u (.inr v)))) :
    ∀ᶠ i in l, (∑ j ∈ (S).toFinset with IsKPEllipticClass j, O F (B i) j) =
      ∑ j ∈ coveringClasses C U with IsKPEllipticClass j, coveringClassPeriod C U (B i) j := by
  have hm (x : X₀) (hp : IsRegularElliptic (x ^ n)) :
      KPSectionOrbitRelation C hr m F U (kpSectionSplitScale n α) x hp := by
    obtain ⟨a,⟨z,hz,ha,hj⟩,hi'⟩ := hi x hp
    apply kpSectionTensorRelation_of_match C hr m α h hp z hz
    rintro t (v | v)
    · rw [kpSectionLinearSlice_finite, kpSectionCoverSlice_finite]
      exact kpTraceFiniteMatch.to_place C v (hf v) hp.1 (hj v)
    · rw [ha]
      exact hi' t v
  have hu : kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε U :=
    kpTraceCoverSplit_antiGenuine D C.levels C.proj (hr).ne' hA α C.ε 1 h.2.2.2.2.1
  suffices h' : ∀ᶠ i in l, (∑ j ∈ (S).toFinset with IsKPEllipticClass j, 1 * O F (B i) j) =
      ∑ j ∈ coveringClasses C U with IsKPEllipticClass j, 1 * coveringClassPeriod C U (B i) j by
    simpa only [one_mul] using h'
  refine C.elliptic_period_comparison hex hν hc hrank h1 F U hu S 1 1 ?_
  intro x hx hp d
  have hpow := (kpElliptic_power_iff hr hζ h1 x).mpr hx
  rw [kpRootOrbitalSum.of_section C hex hν hc F U _ hm x hpow d, kpSectionSplitScale_cancel, one_mul]

/-- In rank at least two the coprimality hypothesis forces odd degree. The
ordinary infinite slice condition therefore suffices. -/
theorem KPSectionTensorPair.elliptic_periods_of_trivial_sign (hrank : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c)
    (hf : ∀ v, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v)))
    (hi : KPSectionInfiniteSlices C f u) :
    ∀ᶠ i in l, (∑ j ∈ (S).toFinset with IsKPEllipticClass j, O F (B i) j) =
      ∑ j ∈ coveringClasses C U with IsKPEllipticClass j, coveringClassPeriod C U (B i) j := by
  apply KPSectionTensorPair.elliptic_periods C hex hν hc α h hrank h1 hf
  intro x hx
  have ho : Odd n := Nat.coprime_two_right.mp (h1 2 (by decide) (by omega)).1
  exact ⟨1, kpTraceStarFamily_of_odd C x ho, hi x hx.1⟩

end Langlands.KazhdanPatterson
