import Langlands.Covering.KazhdanPatterson.KPTraceCentralizerMass
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.Representation.Shahidi.EqualRankExchangeQuotient

/-! # Transport of orbital measure weighted by rational covolume -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G D : Type*} [Group G] [Group D] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace D] [IsTopologicalGroup D] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace D] [BorelSpace D]

/-- The measure whose integral of an orbit function gives the corresponding geometric term. -/
def kpTraceWeightedMeasure {Γ : Subgroup G} {x : G} {μ : Measure G}
    (d : TwistedGeometricMeasures Γ (MonoidHom.id _) x μ) :
    Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) x)) :=
  (d.rational Set.univ).toNNReal • d.orbital

theorem kpTrace_term_eq_integral {Γ : Subgroup G} {x : G} {μ : Measure G}
    (d : TwistedGeometricMeasures Γ (MonoidHom.id _) x μ) (f : G → ℂ) :
    d.term f = ∫ q, twistedOrbitFunction (MonoidHom.id _) x f q ∂kpTraceWeightedMeasure d := by
  rw [kpTraceWeightedMeasure, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rfl

variable [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]

theorem kpTrace_rightHaar_map (p : G →* D) (hp : IsProperMap p) (h : Function.Surjective p)
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (ν : Measure D) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ.map p = c • ν := by
  have hm := hp.continuous.measurable
  have : (μ.map p).IsMulRightInvariant := by
    constructor
    intro y
    obtain ⟨x, rfl⟩ := h y
    rw [Measure.map_map (measurable_mul_const _) hm]
    conv_rhs => rw [← map_mul_right_eq_self μ x]
    rw [Measure.map_map hm (measurable_mul_const _)]
    congr 1
    funext g
    exact (map_mul p g x).symm
  have : IsFiniteMeasureOnCompacts (μ.map p) := by
    constructor
    intro s hs
    rw [Measure.map_apply hm hs.measurableSet]
    exact (hp.isCompact_preimage hs).measure_lt_top
  have : (μ.map p).IsOpenPosMeasure := hp.continuous.isOpenPosMeasure_map h
  exact exists_eq_smul_of_isMulRightInvariant ν _

local notation "C" => twistedCentralizer (MonoidHom.id _)

/-- The ambient normalization suffices to compare the full weighted orbital measures.
The two centralizer measures can be chosen independently. -/
theorem kpTraceWeightedMeasure_map (p : G →* D) (hp : IsProperMap p) (h : Function.Surjective p)
    (Γ : Subgroup G) (Δ : Subgroup D) [DiscreteTopology Γ] [DiscreteTopology Δ]
    (hi : Set.InjOn p Γ) (x : G) (y : D) (hst : C x = (C y).comap p)
    (hr : (Γ ⊓ C x).map p = Δ ⊓ C y)
    [CompactSpace (LeftQuotient (Δ.subgroupOf (C y)))]
    (e : LeftQuotient (C x) ≃ₜ LeftQuotient (C y))
    (he : ∀ g : G, e (Quotient.mk _ g) = Quotient.mk _ (p g))
    {μ : Measure G} {ν : Measure D} (hm : μ.map p = ν)
    (d : TwistedGeometricMeasures Γ (MonoidHom.id _) x μ)
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) y ν) :
    MeasurePreserving e (kpTraceWeightedMeasure d) (kpTraceWeightedMeasure b) := by
  have hT : IsClosed (C y : Set D) := isClosed_twistedCentralizer _ continuous_id _
  have hS : IsClosed (C x : Set G) := by
    rw [hst]
    exact hT.preimage hp.continuous
  let P := kpTraceSubgroupProjection p (C x) (C y) hst.le
  have hsurj : Function.Surjective P := by
    rintro ⟨t, ht⟩
    obtain ⟨g, rfl⟩ := h t
    exact ⟨⟨g, by rw [hst]; exact ht⟩, rfl⟩
  have : LocallyCompactSpace (C y) := hT.locallyCompactSpace
  have : SecondCountableTopology (C y) := TopologicalSpace.Subtype.secondCountableTopology (C y : Set D)
  have := d.rightInvariant
  have := d.finiteOnCompacts
  have := d.openPos
  have := b.rightInvariant
  have := b.finiteOnCompacts
  have := b.openPos
  obtain ⟨c, hc, hC⟩ := kpTrace_rightHaar_map P
    (kpTraceSubgroupProjection_proper p _ _ hst.le hp hS) hsurj d.centralizer b.centralizer
  have hv := kpTrace_centralizer_mass p (C x) (C y) hst.le Γ Δ hi hr hp hS hT hC
    d.rational_compatible (b.rational_compatible.smul_ambient hc)
  have hv' : (d.rational Set.univ).toNNReal = (b.rational Set.univ).toNNReal * c := by
    change (d.rational Set.univ).toReal = ((c : ℝ≥0∞) * b.rational Set.univ).toReal at hv
    rw [ENNReal.toReal_mul,
      ENNReal.coe_toReal, mul_comm] at hv
    exact NNReal.eq hv
  have : (c • b.centralizer).IsOpenPosMeasure := by
    rw [← hC]
    exact (kpTraceSubgroupProjection_proper p _ _ hst.le hp hS).continuous.isOpenPosMeasure_map hsurj
  have hpush : (c • μ).map p = c • ν := by rw [Measure.map_smul c hp.continuous.measurable.aemeasurable, hm]
  have ho := kpTrace_quotient_measurePreserving p _ _ hst.le hp hT hpush hC
    (d.orbital_compatible.smul_ambient hc)
    (Shahidi.compatible_smul_group_and_subgroup c b.orbital_compatible) e he
  rw [kpTraceWeightedMeasure, kpTraceWeightedMeasure, hv', mul_smul]
  exact ho.smul_measure _

end Langlands.KazhdanPatterson
