import Langlands.Covering.KazhdanPatterson.KPCentralQuotientProjection
import Langlands.Covering.KazhdanPatterson.DegreeWindowOrbital
import Langlands.Covering.KazhdanPatterson.KPCoveredRadicalDescent
import Langlands.Analysis.Local.QuotientInvariantComparison
import Langlands.BaseChange.RegularCentralizer
import Langlands.TraceFormula.OpenSubgroupOrbitalIntegral

/-! # Recovering elliptic orbital matching from averages modulo the centre -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson

open MeasureTheory BaseChange JacquetLanglands QuotientIntegration TraceFormula
open NormalizedTwoCocycle.Extension (projection sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "P" => G ⧸ Subgroup.center G

private theorem elliptic_projection_proper (hr : 0 < r) {x : G} (hx : IsRegularElliptic x) :
    IsProperMap (centralOrbitProjection x) := by
  have hC : IsClosed (glCentralizer x : Set G) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  have := leftQuotient_t2Space _ hC
  let j := twistedOrbitFunction (MonoidHom.id G) x (id : G → G)
  have hj : Continuous j := by
    apply (leftQuotient_isOpenQuotientMap (glCentralizer x)).isQuotientMap.continuous_iff.mpr
    exact (continuous_inv.mul continuous_const).mul continuous_id
  have hp := continuous_centralOrbitProjection x
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hp, fun {K} hK => ?_⟩
  obtain ⟨A,_,hA,_,hb⟩ := exists_isCompact_centralConjugators F r hr {x} (j '' K)
    isCompact_singleton (hK.image hj) (by simpa)
  refine hA.of_isClosed_subset (hK.isClosed.preimage hp) ?_
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    intro hg
    refine (hb x rfl g 1 ⟨_,hg,?_⟩).1
    change (g⁻¹)⁻¹ * x * g⁻¹ = (1 : G) * _
    rw [inv_inv, one_mul]

variable [MeasurableSpace (GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F))]
  [BorelSpace (GeneralLinear r F ⧸ Subgroup.center (GeneralLinear r F))]

/-- An invariant orbital measure at a regular elliptic point is a scalar
multiple of the image of a prescribed Haar measure modulo scalars. -/
theorem exists_smul_map_centralOrbitProjection (hr : 0 < r) {x : G} (hx : IsRegularElliptic x)
    (μ : Measure P) [μ.IsHaarMeasure] (ν : Measure (LeftQuotient (glCentralizer x)))
    [ν.Regular] (hν : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) :
    ∃ c : ℝ, ν = ENNReal.ofReal c • μ.map (centralOrbitProjection x) := by
  by_cases hz : ν = 0
  · exact ⟨0, by simp [hz]⟩
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let C := glCentralizer x
  have hC : IsClosed (C : Set G) := by
    rw [show C = _ from glCentralizer_eq_centralizer x]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := inferInstanceAs (SecondCountableTopology ↥(C : Set G))
  let η : Measure C := Measure.haar
  have : η.IsMulRightInvariant := by
    refine ⟨fun t => ?_⟩
    rw [show (· * t) = (t * ·) from funext fun s => glCentralizer_mul_comm hx.1 s t,
      map_mul_left_eq_self]
  have : η.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure η
  have := leftQuotient_secondCountableTopology C
  have := leftQuotient_locallyCompactSpace C
  have := leftQuotient_t2Space C hC
  let p := centralOrbitProjection x
  have hp : IsProperMap p := elliptic_projection_proper hr hx
  have hm := hp.continuous.measurable
  have : IsFiniteMeasureOnCompacts (μ.map p) := by
    constructor
    intro K hK
    rw [Measure.map_apply hm hK.measurableSet]
    exact (hp.isCompact_preimage hK).measure_lt_top
  have : (μ.map p).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hn : μ.map p ≠ 0 := by
    intro h
    have h₁ := congrArg (fun m : Measure (LeftQuotient C) => m Set.univ) h
    simp only [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, Measure.coe_zero,
      Pi.zero_apply] at h₁
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne μ) h₁
  have hi (g : G) : MeasurePreserving (rightTranslate C g) (μ.map p) (μ.map p) := by
    have ht : Continuous (rightTranslate C g) := by
      apply (leftQuotient_isOpenQuotientMap C).isQuotientMap.continuous_iff.mpr
      exact (leftQuotient_isOpenQuotientMap C).continuous.comp (continuous_id.mul continuous_const)
    refine ⟨ht.measurable, ?_⟩
    let z : P := QuotientGroup.mk g⁻¹
    have he : rightTranslate C g ∘ p = p ∘ (z * ·) := by
      funext q
      induction q using QuotientGroup.induction_on with
      | H y =>
        change leftQuotientMap C (y⁻¹ * g) = leftQuotientMap C (g⁻¹ * y)⁻¹
        rw [mul_inv_rev, inv_inv]
    rw [Measure.map_map ht.measurable hm, he, ← Measure.map_map hm (measurable_const_mul z),
      map_mul_left_eq_self]
  obtain ⟨c,_,he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient C hC η ν (μ.map p) hz hn hν hi
  exact ⟨c,he⟩

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
local notation "E" => σ.Extension
local notation "Q" => E ⧸ Subgroup.center E

/-- Compare conjugation averages at a base point and a lift of its power,
using the pushforward of the cover measure for the ordinary group. -/
def HasKPCentralConjComparison [MeasurableSpace Q] (μ : Measure Q) (f : G → ℂ)
    (u : E → ℂ) (x : G) (δ : E) : Prop :=
  (kpWeylDiscriminantFactor (x ^ n) : ℂ) * (∫ q, u (centralConj δ q) ∂μ) =
    (kpWeylDiscriminantFactor x : ℂ) *
      ∫ q, f (centralConj x q) ∂μ.map (kpCentralQuotientProjection σ)

/-- At an elliptic element the same comparison holds for every regular
right-invariant measure on the quotient by its centralizer. -/
theorem HasKPCentralConjComparison.to_identity (D : LocalSplitData (projection σ))
    (hr : 0 < r) (hn : (n : F) ≠ 0) {x : G} (hx : IsRegularElliptic x)
    {δ : E} (hδ : ∀ c ∈ glCentralizer x, Commute (sectionMap σ c) δ)
    {f : G → ℂ} (hf : Continuous f) {u : E → ℂ} (hu : @Continuous _ _ D.topology _ u) :
    letI := D.topology
    ∀ [MeasurableSpace Q] [BorelSpace Q] (μ : Measure Q) [μ.IsHaarMeasure],
    HasKPCentralConjComparison σ μ f u x δ → KPHeckeIntegralIdentity σ f u x δ := by
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ μ hμ he ν hreg hν
  let p := kpCentralQuotientProjection σ
  have hp : Measurable p := (continuous_kpCentralQuotientProjection σ D).measurable
  have : (μ.map p).IsHaarMeasure := isHaarMeasure_map_kpCentralQuotientProjection σ D hn
    (fun a => Subtype.ext a.property) μ
  obtain ⟨c,hc⟩ := exists_smul_map_centralOrbitProjection hr hx (μ.map p) ν hν
  let i := centralOrbitProjection x
  have hi : Measurable i := (continuous_centralOrbitProjection x).measurable
  let a := twistedOrbitFunction (MonoidHom.id G) x f
  let b := coverOrbitFunction σ x δ hδ u
  have ha : Continuous a := by
    apply (leftQuotient_isOpenQuotientMap (glCentralizer x)).isQuotientMap.continuous_iff.mpr
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hb : Continuous b := continuous_coverOrbitFunction σ D x δ hδ hu
  have hbi : Measurable (fun q => b (i q)) := hb.measurable.comp hi
  have he₁ : (fun q => a (i q)) = fun q => f (centralConj x q) := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change f ((g⁻¹)⁻¹ * x * g⁻¹) = f (g * x * g⁻¹)
      rw [inv_inv]
  have he₂ : (fun q => b (i (p q))) = fun q => u (centralConj δ q) := by
    funext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      change u ((sectionMap σ (projection σ g)⁻¹)⁻¹ * δ * sectionMap σ (projection σ g)⁻¹) =
        u (g * δ * g⁻¹)
      rw [← map_inv, sectionMap_inv_mul_mul_eq_of_projection, inv_inv]
  rw [coverOrbitalIntegral_eq_integral_coverOrbitFunction σ x δ hδ]
  change _ * (∫ q, b q ∂ν) = _ * (∫ q, a q ∂ν)
  rw [hc, integral_smul_measure, integral_smul_measure, integral_map hi.aemeasurable hb.aestronglyMeasurable,
    integral_map hi.aemeasurable ha.aestronglyMeasurable, he₁,
    integral_map hp.aemeasurable hbi.aestronglyMeasurable, he₂,
    Complex.real_smul, Complex.real_smul, mul_left_comm, mul_left_comm (kpWeylDiscriminantFactor x : ℂ)]
  exact congrArg (fun z => (↑(ENNReal.ofReal c).toReal : ℂ) * z) he

end Langlands.KazhdanPatterson
