import Langlands.Covering.KazhdanPatterson.KPTraceSplitRational
import Langlands.Covering.KazhdanPatterson.KPTraceGoodTerm
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.TraceFormula.AdelicRegularCentralizer

/-! # Compatible measures for both regular rational centralizers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter Langlands.BaseChange MeasureTheory MeasureTheory.Measure Langlands.Global
open Langlands.TraceFormula JacquetLanglands Langlands.GroupScheme Langlands.QuotientIntegration
open NormalizedTwoCocycle.Extension (projection)
open scoped ENNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section General
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [Group H] [TopologicalSpace H] [LocallyCompactSpace H]

/-- The preimage of a compact neighborhood has finite positive mass and is
conjugation invariant if the homomorphism has commutative image. -/
theorem kpTrace_rightInvariant_of_proper_commuting (p : G →* H) (hp : IsProperMap p)
    (hc : ∀ a b, Commute (p a) (p b)) (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one _ μ
  intro a
  obtain ⟨B, hB, h1⟩ := exists_compact_mem_nhds (p 1)
  let U := p ⁻¹' B
  have hU : IsCompact U := hp.isCompact_preimage hB
  have hm : 0 < μ U := measure_pos_of_mem_nhds μ (hp.continuous.continuousAt h1)
  have he : (· * a) ⁻¹' U = (a * ·) ⁻¹' U := by
    ext x
    change p (x * a) ∈ B ↔ p (a * x) ∈ B
    rw [map_mul, map_mul, (hc x a).eq]
  have h : (μ.map (· * a)) U = μ U := by
    rw [Measure.map_apply (measurable_mul_const _) hU.measurableSet, he,
      ← Measure.map_apply (measurable_const_mul _) hU.measurableSet, map_mul_left_eq_self]
  rw [ModularCharacter.map_mul_right_eq_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
  apply ENNReal.coe_injective
  rw [ENNReal.coe_one]
  exact (ENNReal.mul_left_inj hm.ne' hU.measure_lt_top.ne).mp (h.trans (one_mul _).symm)

local notation "C" => twistedCentralizer (MonoidHom.id G)

/-- Restrict an ambient homomorphism to a centralizer. -/
def kpTraceRestrictToCentralizer (p : G →* H) (x : G) : C x →* H := p.comp (C x).subtype

theorem kpTrace_regular_measures (Γ : Subgroup G) [DiscreteTopology Γ] (x : G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (p : G →* H) (hp : IsProperMap p)
    (hc : ∀ a b : C x, Commute (p a) (p b)) :
    Nonempty (TwistedGeometricMeasures Γ (MonoidHom.id _) x μ) := by
  let S := C x
  let T := Γ.subgroupOf S
  have hS : IsClosed (S : Set G) := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id x
  let : LocallyCompactSpace S := hS.locallyCompactSpace
  let : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  let : SecondCountableTopology T := TopologicalSpace.Subtype.secondCountableTopology (T : Set S)
  let : DiscreteTopology T := discreteTopology_subgroupOf Γ S
  let : BorelSpace S := Subtype.borelSpace (· ∈ S)
  let : BorelSpace T := Subtype.borelSpace (· ∈ T)
  let ν : Measure S := Measure.haar
  have hν : ν.IsMulRightInvariant := kpTrace_rightInvariant_of_proper_commuting
    (kpTraceRestrictToCentralizer p x) (hp.comp hS.isClosedEmbedding_subtypeVal.isProperMap) hc ν
  let : (Measure.count : Measure T).IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete
      toIsMulLeftInvariant := inferInstance
      open_pos := fun _ _ hU => Measure.count_ne_zero hU }
  obtain ⟨ν₁, h₁⟩ := compatibleMeasureExists S hS μ ν
  obtain ⟨ν₂, h₂⟩ := compatibleMeasureExists T Subgroup.isClosed_of_discreteTopology ν Measure.count
  exact ⟨⟨ν, hν, inferInstance, inferInstance, ν₁, ν₂, h₁, h₂⟩⟩
end General

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r

private theorem commute_projected {G : Type*} [Group G] (p : G →* H) (z : G) (x : RationalGL K r)
    (he : (p z).val = AdelicGL.rational K r x) (hx : IsRegularSemisimple x)
    (a b : twistedCentralizer (MonoidHom.id _) z) : Commute (p a) (p b) := by
  have hc (y : twistedCentralizer (MonoidHom.id _) z) :
      Commute (p y).val (AdelicGL.rational K r x) := by
    have hu (t : G) (ht : t ∈ twistedCentralizer (MonoidHom.id _) z) : Commute z t := by
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at ht
      exact ht.symm
    have hy := hu _ y.property
    rw [← he]
    exact ((hy.symm).map p).map (H).subtype
  exact Subtype.ext (adelicGL_commute_of_regular_rational_centralizer K r hx (hc a) (hc b)).eq

theorem kpTrace_linear_measures [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (x : RationalGL K r) (hx : IsRegularSemisimple x) :
    Nonempty (TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) := by
  let := kpTraceNormOneRational_discrete K r
  exact kpTrace_regular_measures Δ (R x) μ (MonoidHom.id H) isProperMap_id
    (commute_projected (MonoidHom.id H) _ x rfl hx)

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

include hσ hπ hA in
theorem kpTrace_cover_measures (hr : r ≠ 0) (x : RationalGL K r) (hx : IsRegularSemisimple x) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant],
      Nonempty (TwistedGeometricMeasures Γ (MonoidHom.id _) (q (σ x)) μ) := by
  intro _ _ μ _ _
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  let := (kpSplitCentreQuotientProjection_isOpenQuotientMap D hOpen hπ hr).locallyCompactSpace
  exact kpTrace_regular_measures Γ _ μ (kpSplitCentreQuotientProjection D hr)
    (isProperMap_kpSplitCentreQuotientProjection D hOpen hπ hr hA)
    (commute_projected _ _ x (kpSplitCentreQuotientProjection_rational D σ hσ hr x) hx)

end Langlands.KazhdanPatterson
