import Langlands.Covering.KazhdanPatterson.KPTraceAveragedTerms

/-! # Reduction of the geometric comparison to ordinary orbit integrals -/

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

private theorem scale_integrals {X : Type*} [MeasurableSpace X] {m : Measure X}
    {f g : X → ℂ} (h : (∫ x, f x ∂m) = ∫ x, g x ∂m) (c : NNReal) :
    (∫ x, f x ∂c • m) = ∫ x, g x ∂c • m := by
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, h]

section Test
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
local notation "Z" => Subgroup.center G

/-- The compact test, central character, measure and cutoff used to evaluate a
geometric class sum at a fixed central character. -/
structure KPTraceCentralTest (Γ : Subgroup G) where
  f : G → ℂ
  continuous : Continuous f
  compact : HasCompactSupport f
  ω : Z →* ℂˣ
  continuous_char : Continuous ω
  trivial : ∀ z : Z, z.val ∈ Γ → ω z = 1
  μ : Measure Z
  invariant : μ.IsMulLeftInvariant
  finite : IsFiniteMeasureOnCompacts μ
  w : Z → ℂ
  cutoff : kpTraceCutoff (Γ.subgroupOf Z) w

variable {Γ : Subgroup G}

/-- The test entered in the trace formula. -/
def KPTraceCentralTest.cut (t : KPTraceCentralTest Γ) : G → ℂ :=
  kpTraceCutoffAverage (Z).subtype t.ω t.μ t.w t.f

/-- The test entered in the orbital matching identity. -/
def KPTraceCentralTest.full (t : KPTraceCentralTest Γ) : G → ℂ := centerAverage t.μ t.ω t.f
end Test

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

include hA in
/-- Compare the two class series from matching on the linear orbit space at
regular elliptic powers. The orbit integrals use the unweighted orbital measure. -/
theorem kpTrace_geometric_comparison (hζ : (primitiveRoots n K).Nonempty) {c : ℤ}
    (hS : kpTraceRationalCentralScalars σ = kpTraceCentralScalars Kˣ n r c)
    (v u : C → ℂ) (hv : Summable v) (hu : Summable u)
    (hs : Function.support v ⊆ Set.range (kpTraceRootIndex (K := K) (n := n) (r := r)))
    (ht : Function.support u ⊆ Set.range (kpTraceClassOfParameter (K := K) (n := n) (r := r) (c := c))) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure G} {ν : Measure H}, μ.map P = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ),
      kpTraceRepresentsTerms Δ R ν s.cut v → kpTraceRepresentsTerms Γ ((q).comp σ) μ t.cut u →
      (∀ (x : RationalGL K r) (hx : IsRegularElliptic (x ^ n)),
        ∃ hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)),
          ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν,
            (∫ z, kpTraceProjectedOrbit D σ hσ hr.ne' hOpen hπ 1 x hx.1 hg t.full z ∂b.orbital) =
              ∫ z, twistedOrbitFunction (MonoidHom.id _) (R x) s.full z ∂b.orbital) →
      ∑' i, u i = ∑' i, v i := by
  intro _ _ _ _ μ ν hm s t hv' hu' hmatch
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
  refine kpTrace_geometric_sum_of_scalar_sums (c := c) hζ hr v u hv hu hs ht ?_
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
