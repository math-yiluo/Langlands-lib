import Langlands.Covering.KazhdanPatterson.KPTraceSplitCentralizer
import Langlands.Covering.KazhdanPatterson.KPTraceCentralizerMass

/-! # Comparison of both quotient measures at a good rational power -/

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

include hσ in
/-- The projection to norm one separates the rational subgroup. -/
theorem kpTraceProjection_injOn : Set.InjOn P Γ := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩ h
  have he : (P (q (σ a))).val = (P (q (σ b))).val := congrArg Subtype.val h
  rw [kpSplitCentreQuotientProjection_rational D σ hσ hr,
    kpSplitCentreQuotientProjection_rational D σ hσ hr] at he
  cases AdelicGL.rational_injective K r he
  rfl

/-- Discreteness of the rational subgroup in norm one, by taking matrix entries. -/
theorem kpTraceNormOneRational_discrete (K : Type) [Field K] [NumberField K] (r : ℕ) :
    DiscreteTopology (adelicDeterminantNormOneRational K r) := by
  let e (x : adelicDeterminantNormOneRational K r) (i j : Fin r) : principalAdeles K :=
    ⟨x.val.val.val i j, by
      obtain ⟨g, hg⟩ := x.property
      change AdelicGL.rational K r g = x.val.val at hg
      rw [← hg]
      exact ⟨g.val i j, rfl⟩⟩
  let : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  have he : Continuous e := continuous_pi fun i => continuous_pi fun j =>
    Continuous.subtype_mk ((Units.continuous_val.comp
      (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem i j) _
  exact DiscreteTopology.of_continuous_injective he fun x y h =>
    Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrFun h i) j))))

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  [Finite A] (hA : ∀ a : A, a ^ n = 1)

/-- Projection between the centralizers on the two sides at a good rational power. -/
def kpTraceCentralizerProjection (a : Kˣ) (x : GeneralLinear r K)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n))) :
    C (q (σ (scalar a * x ^ n))) →* C (R x) :=
  kpTraceSubgroupProjection P _ _ (kpTraceCentralizer_eq_comap D σ hσ hr a x hx hg).le

include hA in
/-- For aligned ambient and centralizer measures, the induced homeomorphism
preserves orbital measures and the rational centralizer volumes agree. -/
theorem kpTraceSplitCentre_measures (a : Kˣ) (x : GeneralLinear r K) (he : IsRegularElliptic x)
    (hx : IsRegularSemisimple (x ^ n)) (hg : IsGoodCoverElement p (σ (scalar a * x ^ n))) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    let S := C (q (σ (scalar a * x ^ n)))
    let T := C (R x)
    let e := kpTraceOrbitHomeomorph D σ hσ hr hOpen hπ a x hx hg
    ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
      [MeasurableSpace (LeftQuotient S)] [BorelSpace (LeftQuotient S)]
      [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
      [MeasurableSpace (LeftQuotient ((Γ).subgroupOf S))]
      [MeasurableSpace (LeftQuotient ((Δ).subgroupOf T))]
      (μG : Measure G) (μH : Measure H) (μS : Measure S) (μT : Measure T)
      [μS.IsMulRightInvariant] [μT.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μT]
      [μT.IsOpenPosMeasure]
      (νS : Measure (LeftQuotient S)) (νT : Measure (LeftQuotient T))
      (vS : Measure (LeftQuotient ((Γ).subgroupOf S))) (vT : Measure (LeftQuotient ((Δ).subgroupOf T))),
      μG.map P = μH → μS.map (kpTraceCentralizerProjection D σ hσ hr a x hx hg) = μT →
      IsCompatible S μG μS νS → IsCompatible T μH μT νT →
      IsCompatible ((Γ).subgroupOf S) μS Measure.count vS →
      IsCompatible ((Δ).subgroupOf T) μT Measure.count vT →
      MeasurePreserving e νS νT ∧ (vS Set.univ).toReal = (vT Set.univ).toReal := by
  intro S T e _ _ _ _ _ _ _ _ _ _ μG μH μS μT _ _ _ _ νS νT vS vT hμ hC hs ht hv hw
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  let := kpTraceNormOneRational_discrete K r
  let := (kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr).locallyCompactSpace
  let : T2Space H :=
    (GeneralLinearGroupPoints.normOneAdelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hp := isProperMap_kpSplitCentreQuotientProjection D hOpen hπ hr hA
  have hst : S ≤ T.comap P := (kpTraceCentralizer_eq_comap D σ hσ hr a x hx hg).le
  have hS : IsClosed (S : Set G) := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _
  have hT : IsClosed (T : Set H) := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _
  have : CompactSpace (LeftQuotient ((Δ).subgroupOf T)) :=
    adelicRegularCentralizerCompactQuotient K r x he.2 he.1
  exact ⟨kpTrace_quotient_measurePreserving P S T hst hp hT hμ hC hs ht e (fun _ => rfl),
    kpTrace_centralizer_mass P S T hst Γ Δ (kpTraceProjection_injOn D σ hσ hr)
      (kpTraceCentralizer_map_rational D σ hσ hr a x hx hg) hp hS hT hC hv hw⟩

end Langlands.KazhdanPatterson
