import Langlands.Covering.KazhdanPatterson.KPTraceCentralTermSum
import Langlands.Covering.KazhdanPatterson.KPTraceSplitRational
import Langlands.Covering.KazhdanPatterson.KPTraceScalarSum
import Langlands.Covering.KazhdanPatterson.KPTraceGoodTerm
import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement

/-! # Central averages of the two regular elliptic term functions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.BaseChange MeasureTheory Langlands.QuotientIntegration Langlands.Global
open Langlands.TraceFormula JacquetLanglands
open GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "C" => ConjClasses (RationalGL K r)

section General
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
local notation "Z" => Subgroup.center G

/-- A class function records the weighted terms for the test `F` on all
regular elliptic rational representatives. -/
def kpTraceRepresentsTerms (Γ : Subgroup G) (σ : RationalGL K r →* G)
    (ν : Measure G) (F : G → ℂ) (v : C → ℂ) : Prop :=
  ∀ x : RationalGL K r, IsRegularElliptic x →
    ∃ b : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) ν, v (ConjClasses.mk x) = b.term F

variable [T2Space G] [SecondCountableTopology G]
  [LocallyCompactSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {ν : Measure G}

theorem kpTraceRepresentsTerms.scalar_sum (σ : RationalGL K r →* G) (A : Subgroup Kˣ)
    (hr : 0 < r) (hi : Function.Injective σ) (hΓ : σ.range = Γ)
    (hA : ∀ a : Kˣ, a ∈ A ↔ σ (scalar a) ∈ Subgroup.center G)
    (p : G →* Ideles K) (hp : Continuous p)
    (he : ∀ a : Kˣ, p (σ (scalar a)) = diagonalUnits K (a ^ r))
    (ω : Z →* ℂˣ) (hω : Continuous ω) (ht : ∀ z : Z, z.val ∈ Γ → ω z = 1)
    (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {w : Z → ℂ} (hw : kpTraceCutoff (Γ.subgroupOf Z) w) {f : G → ℂ} (hc : Continuous f)
    (hf : HasCompactSupport f) {v : C → ℂ}
    (hv : kpTraceRepresentsTerms Γ σ ν (kpTraceCutoffAverage (Z).subtype ω μ w f) v)
    (x : RationalGL K r) (hx : IsRegularElliptic x)
    (hδ : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) (σ x)))
    [CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (σ x))))] :
    ∃ b : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) ν,
      ∑' a : A, v (ConjClasses.mk (scalar a.val * x)) = b.term (centerAverage μ ω f) := by
  obtain ⟨b, _⟩ := hv x hx
  refine ⟨b, kpTrace_rational_term_sum σ A hr hi hΓ hA p hp he ω hω ht μ hw hc hf x hδ b _ ?_⟩
  exact fun a => hv _ (isRegularElliptic_center_mul hx (GeneralLinear.scalarToCenter a.val))
end General

section Linear
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Z" => Subgroup.center H
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r

theorem kpTrace_linear_averaged_term (hr : 0 < r) [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    (ω : Z →* ℂˣ) (hω : Continuous ω) (ht : ∀ z : Z, z.val ∈ Δ → ω z = 1)
    (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    {w : Z → ℂ} (hw : kpTraceCutoff ((Δ).subgroupOf Z) w) {f : H → ℂ} (hc : Continuous f)
    (hf : HasCompactSupport f) {v : C → ℂ}
    (hv : kpTraceRepresentsTerms Δ R ν (kpTraceCutoffAverage (Z).subtype ω μ w f) v)
    (x : RationalGL K r) (hx : IsRegularElliptic x) :
    ∃ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν,
      kpTraceLinearScalarSum v x = b.term (centerAverage μ ω f) := by
  let := kpTraceNormOneRational_discrete K r
  have : CompactSpace (LeftQuotient ((Δ).subgroupOf (twistedCentralizer (MonoidHom.id _) (R x)))) :=
    adelicRegularCentralizerCompactQuotient K r x hx.2 hx.1
  obtain ⟨b, hb⟩ := kpTraceRepresentsTerms.scalar_sum R ⊤ hr kpTraceNormOneEmbedding_injective
    kpTraceNormOneEmbedding_range (fun a => iff_of_true (Subgroup.mem_top _) (kpTraceNormOneEmbedding_center a))
    (kpTraceNormOneDet K r) kpTraceNormOneDet_continuous kpTraceNormOneDet_scalar ω hω ht μ hw hc hf hv x hx
    (isClosed_normOneRationalConjugacyOrbit K r hr.ne' x hx.1 (R x) rfl)
  exact ⟨b, ((Subgroup.topEquiv (G := Kˣ)).toEquiv.tsum_eq
    (fun a => v (ConjClasses.mk (scalar a * x)))).symm.trans hb⟩
end Linear

section Cover
variable {n : ℕ} [NeZero n] {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "Z" => Subgroup.center G

include hσ hπ hA in
theorem kpTrace_cover_averaged_term (hr : 0 < r) {c : ℤ}
    (hS : kpTraceRationalCentralScalars σ = kpTraceCentralScalars Kˣ n r c) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
      (ω : Z →* ℂˣ), Continuous ω → (∀ z : Z, z.val ∈ Γ → ω z = 1) →
      ∀ (μ : Measure Z) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
        {w : Z → ℂ}, kpTraceCutoff ((Γ).subgroupOf Z) w → ∀ {f : G → ℂ}, Continuous f →
        HasCompactSupport f → ∀ {v : C → ℂ},
        kpTraceRepresentsTerms Γ ((q).comp σ) ν (kpTraceCutoffAverage (Z).subtype ω μ w f) v →
        ∀ x : RationalGL K r, IsRegularElliptic (x ^ n) →
        ∃ b : TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ (x ^ n))) ν,
          kpTraceCoverScalarSum n c v x = b.term (centerAverage μ ω f) := by
  intro _ _ ν ω hω ht μ _ _ w hw f hc hf v hv x hx
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr.ne' hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr.ne'
  obtain ⟨hcomp, hclosed⟩ := kpSplitCentreRational_compact_closed D σ hσ hOpen hπ hr.ne' hA (x ^ n) hx
  have : CompactSpace (LeftQuotient ((Γ).subgroupOf
      (twistedCentralizer (MonoidHom.id _) (((q).comp σ) (x ^ n))))) := hcomp
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr.ne'
  refine kpTraceRepresentsTerms.scalar_sum ((q).comp σ) (kpTraceCentralScalars Kˣ n r c) hr
    (kpTraceSplitEmbedding_injective D σ hσ hr.ne') (kpTraceSplitEmbedding_range D σ) ?_
    ((kpTraceNormOneDet K r).comp (kpSplitCentreQuotientProjection D hr.ne'))
    (kpTraceNormOneDet_continuous.comp hq.continuous) (kpTraceSplitDet_scalar D σ hσ hr.ne')
    ω hω ht μ hw hc hf hv _ hx hclosed
  intro a
  rw [← hS]
  exact (kpTraceSplit_center_iff D hr.ne' hOpen hπ hA (σ (scalar a))).symm
end Cover

end Langlands.KazhdanPatterson
