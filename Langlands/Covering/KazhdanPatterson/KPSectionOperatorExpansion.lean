import Langlands.Covering.KazhdanPatterson.KPSectionClassExpansion
import Langlands.Covering.KazhdanPatterson.KPSectionPowerDetector
import Langlands.Covering.KazhdanPatterson.KPTraceOperatorComparison
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison

/-! # Geometric expansion of the compact operator traces on power classes -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global GroupScheme
open NormalizedTwoCocycle.Extension (inl)
open GeneralLinear (scalar determinant)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r

/-- Joint expansion with the two terms written on the same measured quotient
for each root of a regular elliptic power. -/
def KPSectionOperatorExpansion (hr : 0 < r) [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) (F : H → ℂ) (U : M → ℂ) (l b : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  ∃ v u : ConjClasses X → ℂ, KPSectionPowerExpansion n v u l b ∧
    ∀ (x : X) (hx : IsRegularElliptic (x ^ n))
      (d : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν),
      v (ConjClasses.mk x) = d.term F ∧
      u (ConjClasses.mk (x ^ n)) = ∫ z, kpTraceProjectedOrbit D σ hσ hr.ne' C.levels C.proj 1 x
        hx.1 (kpTrace_good_power C hx.1) U z ∂kpTraceWeightedMeasure d

set_option maxHeartbeats 1800000 in
/-- For compact tests, the rational support hypotheses and the determinant power
condition suffice to expand the two traces without a central average. -/
theorem kpSectionOperatorExpansion (hr : 0 < r)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K r
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
    ∀ [MeasurableSpace M] [BorelSpace M] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure M} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant],
      μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ {F : H → ℂ} {U : M → ℂ} {l b : ℂ},
      kpTraceOperatorTrace Δ ν F l → kpTraceOperatorTrace Γ μ U b →
      Continuous F → HasCompactSupport F → Continuous U → HasCompactSupport U →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε U →
      (∀ x : X, (∃ g : H, F (g⁻¹ * R x * g) ≠ 0) → IsRegularElliptic (x ^ n)) →
      (∀ x : X, (∃ g : M, U (g⁻¹ * q (σ x) * g) ≠ 0) →
        IsRegularElliptic x ∧ ∃ y : Kˣ, y ^ n = determinant x) →
      KPSectionOperatorExpansion C hr ν F U l b := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K r
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj hr.ne'
  intro _ _ _ _ μ _ _ ν _ _ hm F U l b hl hb hF hcF hU hcU ha hs ht
  have hA (a : rootsOfUnity n K) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj hr.ne' hA
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr.ne'
  let := hq.locallyCompactSpace
  let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hl' : kpTraceFiniteExpansion Δ R ν F l := by
    refine hl.expansion kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range
      (H).subtype continuous_subtype_val (fun _ => rfl) ?_ hF hcF
      (fun x h => kpTrace_elliptic_of_power x (hs x h))
    intro x hx
    exact ⟨adelicRegularCentralizerCompactQuotient K r x hx.2 hx.1,
      isClosed_normOneRationalConjugacyOrbit K r hr.ne' x hx.1 (R x) rfl⟩
  have hi := kpTraceSplitEmbedding_injective D σ hσ hr.ne'
  have he := kpTraceSplitEmbedding_range D σ
  have hb' : kpTraceFiniteExpansion Γ ((q).comp σ) μ U b :=
    hb.expansion hi he ((H).subtype.comp (kpSplitCentreQuotientProjection D hr.ne'))
      (continuous_subtype_val.comp hq.continuous) (kpSplitCentreQuotientProjection_rational D σ hσ hr.ne')
      (kpSplitCentreRational_compact_closed D σ hσ C.levels C.proj hr.ne' hA) hU hcU
      (fun x h => (ht x h).1)
  obtain ⟨v, hv, hv', hvx⟩ := hl'.class_sum kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range (fun x hx => kpTrace_linear_measures ν x hx.1)
    (S := Set.range (kpTraceRootIndex (K := K) (n := n) (r := r)))
    (fun x _ d hd => kpTraceRootIndex_mem x (hs x (d.exists_orbit_ne_zero_of_term_ne_zero F hd)))
  have hpow (x : X) (hx : IsRegularElliptic x)
      (d : TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ x)) μ) (hd : d.term U ≠ 0) :
      ConjClasses.mk x ∈ Set.range (Subtype.val : kpTracePowerClasses K n r → ConjClasses X) := by
    have hg := kpTrace_good_of_term_ne_zero D σ hσ hr.ne' C.levels C.proj hA C.ε x hx.1 d ha hd
    have hp := (WeilHilbertSymbol.good_rational_iff_normalize_pow hζ c C.hc C.ρ C.hJ C.s C.hs
      C.hcoeff kpGoodRegularSupport hr σ hσ x hx).mp hg
    obtain ⟨y, hy⟩ := kpSection_power_of_normalize c x
      (ht x (d.exists_orbit_ne_zero_of_term_ne_zero U hd)).2 hp
    exact ⟨⟨_, y, hy.symm ▸ hx, congrArg ConjClasses.mk hy⟩, rfl⟩
  obtain ⟨u, hu, hu', hux⟩ := hb'.class_sum hi he
    (fun x hx => kpTrace_cover_measures D σ hσ C.levels C.proj hA hr.ne' x hx.1 μ) hpow
  refine ⟨v, u, ⟨hv, hu, hv', hu'⟩, ?_⟩
  intro x hx d
  refine ⟨hvx x d, ?_⟩
  have hx' : IsRegularElliptic (scalar 1 * x ^ n) := by rw [map_one, one_mul]; exact hx
  obtain ⟨d'⟩ := kpTrace_cover_measures D σ hσ C.levels C.proj hA hr.ne' _ hx'.1 μ
  have hux' := hux (scalar 1 * x ^ n) d'
  rw [show x ^ n = scalar 1 * x ^ n by rw [map_one, one_mul]]
  exact hux'.trans (kpTrace_good_term D σ hσ hr.ne' C.levels C.proj hA 1 x
    (kpTrace_elliptic_of_power x hx) hx.1 (kpTrace_good_power C hx.1) hm d' d U)

end Langlands.KazhdanPatterson
