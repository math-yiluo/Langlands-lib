import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.InductiveDimension.Classes

/-! # Weighted joint laws from scaling on clopen rectangles -/

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal

namespace Langlands.Global.WeilSiegel

variable {E Z : Type*} [MeasurableSpace Z] [MeasurableSpace E]

/-- The joint distribution of a pair of observables weighted by the positive
part of the real component of a test. -/
def weightedPair (ξ : Measure Z) (p : Z → E × E) (f : Z → ℂ) : Measure (E × E) :=
  (ξ.withDensity fun z => ENNReal.ofReal (f z).re).map p

variable [TopologicalSpace E] [SecondCountableTopology E] [ZeroDimensionalSpace E]
    [BorelSpace E] {ξ : Measure Z} {p : Z → E × E} {f : Z → ℂ}
    {ρ μ : Measure E} [IsFiniteMeasure ρ]

private theorem clopen_product (η : Measure (E × E)) [IsFiniteMeasure η]
    (h : ∀ B : Set E, IsClopen B → ∃ C : ℝ≥0∞, ∀ A : Set E, IsClopen A →
      η (A ×ˢ B) = ρ A * C) : ρ univ • η = ρ.prod (η.map Prod.snd) := by
  have he (A B : Set E) (ha : IsClopen A) (hb : IsClopen B) :
      (ρ univ • η) (A ×ˢ B) = ρ.prod (η.map Prod.snd) (A ×ˢ B) := by
    obtain ⟨C,hC⟩ := h B hb
    rw [Measure.smul_apply, smul_eq_mul, prod_prod,
      Measure.map_apply measurable_snd hb.2.measurableSet,
      show Prod.snd ⁻¹' B = (univ : Set E) ×ˢ B by ext; simp,
      hC A ha, hC _ isClopen_univ,mul_left_comm]
  have hpi : IsPiSystem {A : Set E | IsClopen A} := fun _ ha _ hb _ => IsClopen.inter ha hb
  have ht := (isTopologicalBasis_isClopen (X := E)).prod (isTopologicalBasis_isClopen (X := E))
  symm
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans ht.borel_eq_generateFrom)
    (hpi.prod hpi) ?_ ?_
  · rintro _ ⟨A,ha,B,hb,rfl⟩
    exact (he A B ha hb).symm
  · simpa using (he univ univ isClopen_univ isClopen_univ).symm

/-- If every clopen second-coordinate restriction leaves the first-coordinate
law proportional to `ρ`, the weighted pair has a product law after scaling. -/
theorem weightedPair_product (hp : Measurable p) (hi : Integrable f ξ) (hn : ∀ z, 0 ≤ (f z).re)
    (h : ∀ B : Set E, IsClopen B → ∃ C : ℂ, ∀ A : Set E, IsClopen A →
      (∫ z in p ⁻¹' (A ×ˢ B), f z ∂ξ) = (ρ.real A : ℂ) * C) :
    ρ univ • weightedPair ξ p f = ρ.prod ((weightedPair ξ p f).map Prod.snd) := by
  have he (s : Set (E × E)) (hs : MeasurableSet s) : weightedPair ξ p f s =
      ENNReal.ofReal (∫ z in p ⁻¹' s, f z ∂ξ).re := by
    rw [weightedPair, Measure.map_apply hp hs,withDensity_apply _ (hp hs),
      ← show (∫ z in p ⁻¹' s, (f z).re ∂ξ) = (∫ z in p ⁻¹' s, f z ∂ξ).re from integral_re hi.integrableOn]
    exact (ofReal_integral_eq_lintegral_ofReal hi.re.integrableOn (ae_of_all _ hn)).symm
  let : IsFiniteMeasure (weightedPair ξ p f) := ⟨by rw [he _ .univ]; exact ENNReal.ofReal_lt_top⟩
  apply clopen_product
  intro B hb
  obtain ⟨C,hC⟩ := h B hb
  refine ⟨ENNReal.ofReal C.re, fun A ha => ?_⟩
  rw [he _ (ha.2.measurableSet.prod hb.2.measurableSet),hC A ha,Complex.re_ofReal_mul,
    ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ρ A)]

/-- Transfer a product almost-everywhere property to points of positive
weight, using absolute continuity of the unweighted second marginal. -/
theorem ae_of_weightedPair [SFinite μ] (hp : Measurable p) (hi : Integrable f ξ)
    (hn : ∀ z, 0 ≤ (f z).re) (hρ : ρ univ ≠ 0) (hρμ : ρ ≪ μ)
    (hac : ξ.map (Prod.snd ∘ p) ≪ μ)
    (h : ∀ B : Set E, IsClopen B → ∃ C : ℂ, ∀ A : Set E, IsClopen A →
      (∫ z in p ⁻¹' (A ×ˢ B), f z ∂ξ) = (ρ.real A : ℂ) * C)
    {P : E × E → Prop} (hP : ∀ᵐ w ∂μ.prod μ, P w) :
    ∀ᵐ z ∂ξ, 0 < (f z).re → P (p z) := by
  have hs : (weightedPair ξ p f).map Prod.snd ≪ μ := by
    rw [weightedPair, Measure.map_map measurable_snd hp]
    exact ((withDensity_absolutelyContinuous _ _).map (measurable_snd.comp hp)).trans hac
  have ha : weightedPair ξ p f ≪ μ.prod μ := by
    apply (absolutelyContinuous_smul hρ).trans
    rw [weightedPair_product hp hi hn h]
    exact hρμ.prod hs
  have he := ae_of_ae_map (μ := ξ.withDensity fun z => ENNReal.ofReal (f z).re)
    hp.aemeasurable (hP.filter_mono ha.ae_le)
  rw [ae_withDensity_iff' (f := fun z => ENNReal.ofReal (f z).re) hi.re.aemeasurable.ennreal_ofReal] at he
  exact he.mono fun z hz hpos => hz (ENNReal.ofReal_pos.mpr hpos).ne'

end Langlands.Global.WeilSiegel
