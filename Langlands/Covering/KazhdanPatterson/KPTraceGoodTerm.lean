import Langlands.Covering.KazhdanPatterson.KPTraceSplitMeasures
import Langlands.Covering.KazhdanPatterson.KPTraceWeightedMeasure

/-! # The good covering term on the linear orbit space -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple)
open GeneralLinear (scalar)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (hr : r ≠ 0)

local notation "G" => (D.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "P" => kpSplitCentreQuotientProjection D hr
local notation "p" => kpNumberFieldAdelicProjection D
local notation "R" => adelicDeterminantNormOnePoint K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r

open MeasureTheory NumberField _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.JacquetLanglands (IsRegularElliptic)
variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

open _root_.Topology Langlands.BaseChange
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The good orbit integrand on the norm-one group modulo the centralizer of the root. -/
def kpTraceProjectedOrbit (a : Kˣ) (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n)))
    (f : G → ℂ) : LeftQuotient (C (R x)) → ℂ :=
  letI := D.adelicTopology
  twistedOrbitFunction (MonoidHom.id _) (q (σ (scalar a * x ^ n))) f ∘
    (kpTraceOrbitHomeomorph D σ hσ hr hOpen hπ a x hx hg).symm

theorem kpTraceProjectedOrbit_mk (a : Kˣ) (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n)))
    (f : G → ℂ) (z : G) :
    kpTraceProjectedOrbit D σ hσ hr hOpen hπ a x hx hg f (Quotient.mk _ (P z)) =
      f (z⁻¹ * q (σ (scalar a * x ^ n)) * z) := by
  let := D.adelicTopology
  let e := kpTraceOrbitHomeomorph D σ hσ hr hOpen hπ a x hx hg
  change twistedOrbitFunction (MonoidHom.id _) (q (σ (scalar a * x ^ n))) f
    (e.symm (e (Quotient.mk _ z))) = _
  rw [e.symm_apply_apply]
  rfl

variable [Finite A] (hA : ∀ a : A, a ^ n = 1)

include hA hπ hOpen in
/-- Pushing the covering measure to norm one gives a two-sided Haar measure. -/
theorem kpTraceProjection_haar :
    letI := D.adelicTopology
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
      (μ.map P).IsHaarMeasure ∧ (μ.map P).IsMulRightInvariant := by
  intro _ _ _ _ μ _ _
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr
  let := hq.locallyCompactSpace
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hp := isProperMap_kpSplitCentreQuotientProjection D hOpen hπ hr hA
  refine ⟨Measure.isHaarMeasure_map μ P hp.continuous hq.surjective
    (hasBasis_cocompact.tendsto_right_iff.mpr fun K hK =>
      (hp.isCompact_preimage hK).compl_mem_cocompact), ⟨fun y => ?_⟩⟩
  obtain ⟨z, rfl⟩ := hq.surjective y
  rw [Measure.map_map (measurable_mul_const _) hp.continuous.measurable]
  conv_rhs => rw [← map_mul_right_eq_self μ z]
  rw [Measure.map_map hp.continuous.measurable (measurable_mul_const _)]
  congr 1
  funext t
  exact (map_mul P t z).symm

include hA in
/-- Express the whole good covering term as an integral on the linear orbit space,
using any compatible linear measures for the projected ambient measure. -/
theorem kpTrace_good_term (a : Kˣ) (x : GeneralLinear r K) (he : IsRegularElliptic x)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n))) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      {μ : Measure G} {ν : Measure H}, μ.map P = ν →
      ∀ (d : TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ (scalar a * x ^ n))) μ)
        (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) ν) (f : G → ℂ),
        d.term f = ∫ z, kpTraceProjectedOrbit D σ hσ hr hOpen hπ a x hx hg f z
          ∂kpTraceWeightedMeasure b := by
  intro _ _ _ _ μ ν hm d b f
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  let := kpTraceNormOneRational_discrete K r
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr
  let := hq.locallyCompactSpace
  let := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hp := isProperMap_kpSplitCentreQuotientProjection D hOpen hπ hr hA
  have : CompactSpace (LeftQuotient ((Δ).subgroupOf (C (R x)))) :=
    adelicRegularCentralizerCompactQuotient K r x he.2 he.1
  let e := kpTraceOrbitHomeomorph D σ hσ hr hOpen hπ a x hx hg
  have hpw := kpTraceWeightedMeasure_map P hp hq.surjective Γ Δ (kpTraceProjection_injOn D σ hσ hr)
    _ _ (kpTraceCentralizer_eq_comap D σ hσ hr a x hx hg)
    (kpTraceCentralizer_map_rational D σ hσ hr a x hx hg) e (fun _ => rfl) hm d b
  rw [kpTrace_term_eq_integral, ← hpw.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    induction z using Quotient.inductionOn with
    | h z => exact (kpTraceProjectedOrbit_mk D σ hσ hr hOpen hπ a x hx hg f z).symm

end Langlands.KazhdanPatterson
