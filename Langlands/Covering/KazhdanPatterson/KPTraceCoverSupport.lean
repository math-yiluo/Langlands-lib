import Langlands.Covering.KazhdanPatterson.KPTraceClassSeries
import Langlands.Covering.KazhdanPatterson.KPTraceBadOrbits
import Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures

/-! # Support of the covering class series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.BaseChange MeasureTheory Langlands.Global Langlands.TraceFormula
open JacquetLanglands Langlands.GroupScheme Langlands.QuotientIntegration
open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
open private commute_projected from Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures

variable {A : Type*} [CommGroup A]

section General
variable {G : Type*} [Group G] (i : A →* G) (ε : FaithfulCoefficientCharacter A)

/-- The transformation law of a test under the coefficient group. -/
def kpTraceAntiGenuine (f : G → ℂ) : Prop :=
  ∀ a g, f (i a * g) = ((ε.val a)⁻¹ : ℂˣ) * f g

local notation "Z" => Subgroup.center G

theorem kpTraceAntiGenuine.cutoff [MeasurableSpace Z] {f : G → ℂ}
    (hf : kpTraceAntiGenuine i ε f) (ω : Z →* ℂˣ) (μ : Measure Z) (w : Z → ℂ) :
    kpTraceAntiGenuine i ε (kpTraceCutoffAverage (Z).subtype ω μ w f) := by
  intro a g
  unfold kpTraceCutoffAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change w z * (f (z.val * (i a * g)) * _) = _
    rw [← mul_assoc z.val, ← Subgroup.mem_center_iff.mp z.property (i a), mul_assoc (i a), hf a]
    simp only [Subgroup.coe_subtype]
    ring
end General

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "p" => kpNumberFieldAdelicProjection D
local notation "P" => kpSplitCentreQuotientProjection D hr
local notation "i" => MonoidHom.comp q (inl D.cocycle)

include hσ hr hπ hA in
theorem kpTrace_good_of_term_ne_zero (ε : FaithfulCoefficientCharacter A)
    (x : RationalGL K r) (hx : IsRegularSemisimple x) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
      (d : TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ x)) μ) {f : G → ℂ},
      kpTraceAntiGenuine i ε f → d.term f ≠ 0 → IsGoodCoverElement p (σ x) := by
  intro _ _ μ d f hf hn
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := (kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr).locallyCompactSpace
  let S := twistedCentralizer (MonoidHom.id G) (q (σ x))
  have hs : IsClosed (S : Set G) := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id _
  let : LocallyCompactSpace S := hs.locallyCompactSpace
  let : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  let : BorelSpace S := Subtype.borelSpace (· ∈ S)
  let ν : Measure S := Measure.haar
  have hν : ν.IsMulRightInvariant := kpTrace_rightInvariant_of_proper_commuting
    (kpTraceRestrictToCentralizer P (q (σ x)))
    ((isProperMap_kpSplitCentreQuotientProjection D hOpen hπ hr hA).comp hs.isClosedEmbedding_subtypeVal.isProperMap)
    (commute_projected P _ x (kpSplitCentreQuotientProjection_rational D σ hσ hr x) hx) ν
  by_contra hb
  have hbad : ¬ IsGoodCoverElement (projection D.cocycle) (σ x) := by
    intro h
    apply hb
    intro y hy
    apply h y
    exact Commute.of_map (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).toMulEquiv.injective hy
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.openPos
  let := d.orbital_compatible.regular
  have hz := antiGenuine_image_orbitalIntegral_eq_zero D.cocycle q
    (QuotientGroup.mk'_surjective _) ε _ hbad ν d.orbital d.orbital_compatible.nonzero
    d.orbital_compatible.right_invariant f hf
  apply hn
  exact mul_eq_zero_of_right _ hz

include hσ hr hπ hA in
theorem kpTrace_cover_support (ε : FaithfulCoefficientCharacter A) {c : ℤ}
    (hcrit : ∀ x : RationalGL K r, IsRegularElliptic x → IsGoodCoverElement p (σ x) →
      ∃ (a : kpTraceCentralScalars Kˣ n r c) (y : RationalGL K r),
        x = scalar a.val * y ^ n ∧ IsRegularElliptic (y ^ n))
    {m : ℕ} (γ : Fin m → RationalGL K r) (he : ∀ j, IsRegularElliptic (γ j)) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
      (d : ∀ j, TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ (γ j))) μ) {f : G → ℂ},
      kpTraceAntiGenuine i ε f → Function.support (kpTraceClassSeries (σ := (q).comp σ) γ d f) ⊆
        Set.range (kpTraceClassOfParameter (K := K) (n := n) (r := r) (c := c)) := by
  intro _ _ μ d f hf
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  apply kpTraceClassSeries_support
  intro j hj
  have hg := kpTrace_good_of_term_ne_zero D σ hσ hr hOpen hπ hA ε _ (he j).1 (d j) hf hj
  obtain ⟨a, y, hy, hx⟩ := hcrit _ (he j) hg
  rw [hy]
  exact exists_kpTraceClassOfParameter a.property y hx

end Langlands.KazhdanPatterson
