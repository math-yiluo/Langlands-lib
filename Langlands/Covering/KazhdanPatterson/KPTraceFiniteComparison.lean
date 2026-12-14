import Langlands.Covering.KazhdanPatterson.KPTraceGeometricComparison
import Langlands.Covering.KazhdanPatterson.KPTraceCoverSupport
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCancellation

/-! # Comparison of finite regular elliptic expansions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.BaseChange MeasureTheory Langlands.QuotientIntegration Langlands.Global
open Langlands.TraceFormula JacquetLanglands Langlands.GroupScheme
open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open NormalizedTwoCocycle.Extension (inl)
open private scale_integrals from Langlands.Covering.KazhdanPatterson.KPTraceGeometricComparison

/-- A finite regular elliptic expansion of a trace value, valid for each choice
of compatible geometric measures. The list covers all nonzero rational orbits. -/
def kpTraceFiniteExpansion {K : Type} [Field K] {r : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) (σ : RationalGL K r →* G) (μ : Measure G) (f : G → ℂ) (t : ℂ) : Prop :=
  ∃ (m : ℕ) (γ : Fin m → RationalGL K r),
    (∀ j k, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ (γ k)) → j = k) ∧
    (∀ j, IsRegularElliptic (γ j)) ∧
    (∀ x : RationalGL K r, (∃ g : G, f (g⁻¹ * σ x * g) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id _) (σ (γ j)) (σ x)) ∧
    ∀ d : ∀ j, TwistedGeometricMeasures Γ (MonoidHom.id _) (σ (γ j)) μ,
      t = ∑ j, (d j).term f

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : 0 < r)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "P" => kpSplitCentreQuotientProjection D hr.ne'
local notation "p" => kpNumberFieldAdelicProjection D
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "C" => ConjClasses (RationalGL K r)

set_option maxHeartbeats 1000000 in
include hA in
/-- From finite expansions to equality of traces, allowing cancellation after
central averaging at the exceptional linear elements. -/
theorem kpTrace_finite_comparison (hζ : (primitiveRoots n K).Nonempty) {c : ℤ}
    (ε : FaithfulCoefficientCharacter A)
    (hS : kpTraceRationalCentralScalars σ = kpTraceCentralScalars Kˣ n r c)
    (hcrit : ∀ x : RationalGL K r, IsRegularElliptic x → IsGoodCoverElement p (σ x) →
      ∃ (a : kpTraceCentralScalars Kˣ n r c) (y : RationalGL K r),
        x = scalar a.val * y ^ n ∧ IsRegularElliptic (y ^ n)) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure H}, μ.map P = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {L U : ℂ},
      kpTraceFiniteExpansion Δ R ν s.cut L → kpTraceFiniteExpansion Γ ((q).comp σ) μ t.cut U →
      kpTraceAntiGenuine ((q).comp (inl D.cocycle)) ε t.f →
      (∀ x : RationalGL K r, IsRegularElliptic x → ¬ IsRegularElliptic (x ^ n) →
        ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν,
          orbitalIntegral (R x) b.orbital s.full = 0) →
      (∀ (x : RationalGL K r) (hx : IsRegularElliptic (x ^ n)),
        ∃ hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)),
          ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν,
            (∫ z, kpTraceProjectedOrbit D σ hσ hr.ne' hOpen hπ 1 x hx.1 hg t.full z ∂b.orbital) =
              ∫ z, twistedOrbitFunction (MonoidHom.id _) (R x) s.full z ∂b.orbital) →
      U = L := by
  intro _ _ _ _ μ _ _ ν hm s t L U hL hU hanti hz hmatch
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr.ne'
  let := hq.locallyCompactSpace
  let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  let := s.invariant
  let := s.finite
  let := t.invariant
  let := t.finite
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr.ne' hA
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr.ne'
  let := kpTraceNormOneRational_discrete K r
  have hν : ν.IsHaarMeasure ∧ ν.IsMulRightInvariant := by
    rw [← hm]
    exact kpTraceProjection_haar D hr.ne' hOpen hπ hA μ
  obtain ⟨hl, hr'⟩ := hν
  obtain ⟨m, γ, hd, he, hc, hsum⟩ := hL
  obtain ⟨k, δ, hd', he', hc', hsum'⟩ := hU
  let b₀ (j : Fin m) := (kpTrace_linear_measures ν (γ j) (he j).1).some
  let d₀ (j : Fin k) := (kpTrace_cover_measures D σ hσ hOpen hπ hA hr.ne' (δ j) (he' j).1 μ).some
  let v : C → ℂ := kpTraceClassSeries (σ := R) γ b₀ s.cut
  let u : C → ℂ := kpTraceClassSeries (σ := (q).comp σ) δ d₀ t.cut
  have hi := kpTraceSplitEmbedding_injective D σ hσ hr.ne'
  have heq := kpTraceSplitEmbedding_range D σ
  have hv : HasSum v L := (hsum b₀).symm ▸ (kpTraceClassSeries_hasSum
    kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range γ b₀ s.cut hd)
  have hu : HasSum u U := (hsum' d₀).symm ▸ (kpTraceClassSeries_hasSum hi heq δ d₀ t.cut hd')
  have hv' : kpTraceRepresentsTerms Δ R ν s.cut v := kpTraceClassSeries_represents
    kpTraceNormOneEmbedding_injective kpTraceNormOneEmbedding_range γ b₀ s.cut hd hc
    (fun x hx => kpTrace_linear_measures ν x hx.1)
  have hu' : kpTraceRepresentsTerms Γ ((q).comp σ) μ t.cut u := kpTraceClassSeries_represents
    hi heq δ d₀ t.cut hd' hc' (fun x hx => kpTrace_cover_measures D σ hσ hOpen hπ hA hr.ne' x hx.1 μ)
  have hs : Function.support v ⊆ {X | ∃ x : RationalGL K r, ConjClasses.mk x = X ∧ IsRegularElliptic x} :=
    kpTraceClassSeries_support (σ := R) γ b₀ s.cut
      (S := {X | ∃ x : RationalGL K r, ConjClasses.mk x = X ∧ IsRegularElliptic x})
      (fun j _ => ⟨γ j, rfl, he j⟩)
  have ht := kpTrace_cover_support D σ hσ hr.ne' hOpen hπ hA ε hcrit δ he' d₀
    (kpTraceAntiGenuine.cutoff _ _ hanti t.ω t.μ t.w)
  refine hu.tsum_eq.symm.trans (Eq.trans ?_ hv.tsum_eq)
  refine kpTrace_geometric_sum_of_cancellation (c := c) hζ hr v u hv.summable hu.summable (fun _ hx => hs hx) ht ?_ ?_
  · intro x hx hn
    obtain ⟨b, hb⟩ := kpTrace_linear_averaged_term hr s.ω s.continuous_char s.trivial s.μ s.cutoff
      s.continuous s.compact hv' x hx
    exact hb.trans (mul_eq_zero_of_right _ (hz x hx hn b))
  intro x hx
  have he := kpTrace_elliptic_of_power x hx
  obtain ⟨hg, h⟩ := hmatch x hx
  obtain ⟨b, hb⟩ := kpTrace_linear_averaged_term hr s.ω s.continuous_char s.trivial s.μ s.cutoff
    s.continuous s.compact hv' x he
  have hd : ∃ d : TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ (scalar 1 * x ^ n))) μ,
      kpTraceCoverScalarSum n c u x = d.term t.full := by
    rw [map_one, one_mul]
    exact kpTrace_cover_averaged_term D σ hσ hOpen hπ hA hr hS t.ω t.continuous_char t.trivial t.μ
      t.cutoff t.continuous t.compact hu' x hx
  obtain ⟨d, hd⟩ := hd
  change kpTraceLinearScalarSum v x = b.term s.full at hb
  refine hd.trans ((kpTrace_good_term D σ hσ hr.ne' hOpen hπ hA 1 x he hx.1 hg hm d b t.full).trans
    (Eq.trans ?_ ((kpTrace_term_eq_integral b s.full).symm.trans hb.symm)))
  exact scale_integrals (h b) (b.rational Set.univ).toNNReal

end Langlands.KazhdanPatterson
