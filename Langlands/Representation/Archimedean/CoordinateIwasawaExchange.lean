import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Measure

/-! # Exchanging two Iwasawa coordinate integrals of a covariant function -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace Langlands.Archimedean.CoordinateIwasawaExchange

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

variable {G : Type*} [Semigroup G] [MeasurableSpace G] [MeasurableMul₂ G]
  {K X Z : Type*} [MeasurableSpace K] [MeasurableSpace X] [MeasurableSpace Z]

private theorem enorm_coe_nnreal (r : ℝ≥0) : ‖((r : ℝ) : ℂ)‖ₑ = (r : ℝ≥0∞) := by
  rw [← ofReal_norm]
  simp

/-- The point `a(z) b(x) κ(k)` of a coordinate system `((k, x), z)`. -/
def coordinatePoint (κ : K → G) (b : X → G) (a : Z → G) (p : (K × X) × Z) : G :=
  a p.2 * b p.1.2 * κ p.1.1

theorem measurable_coordinatePoint {κ : K → G} {b : X → G} {a : Z → G} (hκ : Measurable κ)
    (hb : Measurable b) (ha : Measurable a) : Measurable (coordinatePoint κ b a) :=
  ((ha.comp measurable_snd).mul (hb.comp (measurable_snd.comp measurable_fst))).mul
    (hκ.comp (measurable_fst.comp measurable_fst))

/-- A measure on `G` given by an iterated Iwasawa formula `∫_G f = c ∫_Z ∫_X ∫_K f(a(z) b(x) κ(k))`
is the image of `(c μK ⊗ μX) ⊗ μZ` under the coordinate point map. -/
theorem eq_map_coordinatePoint {κ : K → G} {b : X → G} {a : Z → G} (hκ : Measurable κ)
    (hb : Measurable b) (ha : Measurable a) {μG : Measure G} {μK : Measure K} {μX : Measure X}
    {μZ : Measure Z} [SFinite μK] [SFinite μX] [SFinite μZ] (c : ℝ≥0∞)
    (h : ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ z, ∫⁻ x, ∫⁻ k, f (a z * b x * κ k) ∂μK ∂μX ∂μZ) :
    μG = ((c • μK.prod μX).prod μZ).map (coordinatePoint κ b a) := by
  have hpt := measurable_coordinatePoint hκ hb ha
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hF : Measurable fun p : (K × X) × Z => f (coordinatePoint κ b a p) := hf.comp hpt
  rw [h f hf, lintegral_map hf hpt, Measure.prod_smul_left, lintegral_smul_measure,
    lintegral_prod_symm' _ hF]
  have key : ∀ z : Z, ∫⁻ x, ∫⁻ k, f (a z * b x * κ k) ∂μK ∂μX =
      ∫⁻ q : K × X, f (coordinatePoint κ b a (q, z)) ∂(μK.prod μX) := by
    intro z
    have hq : Measurable fun q : K × X => f (coordinatePoint κ b a (q, z)) :=
      have h0 := hF.comp (measurable_prodMk_right (y := z))
      h0
    exact (lintegral_prod_symm' _ hq).symm
  simp only [key, smul_eq_mul]

variable {κ : K → G} {b : X → G} {a : Z → G} (hκ : Measurable κ) (hb : Measurable b)
  (ha : Measurable a) {μG : Measure G} {ν : Measure (K × X)} {μZ : Measure Z}
  [SFinite ν] [SFinite μZ]
  (hX : μG = (ν.prod μZ).map (coordinatePoint κ b a))
  {ε : Z → ℝ≥0} (hε : Measurable ε) {β : G → ℝ≥0} (hβm : Measurable β)
  (hβ : ∀ g, ∫⁻ z, (ε z : ℝ≥0∞) * β (a z * g) ∂μZ = 1)
  {Ψ : G → ℂ} (hΨm : Measurable Ψ) (hΨ : ∀ z g, Ψ (a z * g) = (ε z : ℂ) * Ψ g)

include hκ hb ha hX hε hβm hβ hΨm hΨ

/-- The norm of `β Ψ` on `G` integrates to that of `Ψ` on the coordinates `(k, x)`. -/
theorem lintegral_norm_mul_eq :
    ∫⁻ g, ‖(β g : ℂ) * Ψ g‖ₑ ∂μG = ∫⁻ p : K × X, ‖Ψ (b p.2 * κ p.1)‖ₑ ∂ν := by
  have hpt := measurable_coordinatePoint hκ hb ha
  have hfm : Measurable fun g => ‖(β g : ℂ) * Ψ g‖ₑ :=
    ((Complex.measurable_ofReal.comp (measurable_coe_nnreal_real.comp hβm)).mul hΨm).enorm
  rw [hX, lintegral_map hfm hpt, lintegral_prod (fun q : (K × X) × Z =>
    ‖(β (coordinatePoint κ b a q) : ℂ) * Ψ (coordinatePoint κ b a q)‖ₑ) (hfm.comp hpt).aemeasurable]
  refine lintegral_congr fun p => ?_
  have h1 : ∀ z, ‖(β (coordinatePoint κ b a (p, z)) : ℂ) * Ψ (coordinatePoint κ b a (p, z))‖ₑ =
      ‖Ψ (b p.2 * κ p.1)‖ₑ * ((ε z : ℝ≥0∞) * β (a z * (b p.2 * κ p.1))) := by
    intro z
    have hpz : coordinatePoint κ b a (p, z) = a z * (b p.2 * κ p.1) := by
      simp only [coordinatePoint, mul_assoc]
    rw [hpz, hΨ, enorm_mul, enorm_mul, enorm_coe_nnreal, enorm_coe_nnreal]
    ring
  simp_rw [h1]
  rw [lintegral_const_mul, hβ, mul_one]
  exact (measurable_coe_nnreal_ennreal.comp hε).mul
    (measurable_coe_nnreal_ennreal.comp (hβm.comp (ha.mul_const _)))

/-- Integrability transfers between `β Ψ` on `G` and `Ψ` on the coordinates `(k, x)`. -/
theorem integrable_mul_iff :
    Integrable (fun g => (β g : ℂ) * Ψ g) μG ↔ Integrable (fun p : K × X => Ψ (b p.2 * κ p.1)) ν := by
  have hfm : Measurable fun g => (β g : ℂ) * Ψ g :=
    (Complex.measurable_ofReal.comp (measurable_coe_nnreal_real.comp hβm)).mul hΨm
  have hgm : Measurable fun p : K × X => Ψ (b p.2 * κ p.1) :=
    hΨm.comp ((hb.comp measurable_snd).mul (hκ.comp measurable_fst))
  rw [Integrable, Integrable, hasFiniteIntegral_iff_enorm, hasFiniteIntegral_iff_enorm,
    lintegral_norm_mul_eq hκ hb ha hX hε hβm hβ hΨm hΨ]
  exact ⟨fun h => ⟨hgm.aestronglyMeasurable, h.2⟩, fun h => ⟨hfm.aestronglyMeasurable, h.2⟩⟩

/-- The integral of `β Ψ` over `G` is the integral of `Ψ` over the coordinates `(k, x)`. -/
theorem integral_mul_eq (hint : Integrable (fun p : K × X => Ψ (b p.2 * κ p.1)) ν) :
    ∫ g, (β g : ℂ) * Ψ g ∂μG = ∫ p : K × X, Ψ (b p.2 * κ p.1) ∂ν := by
  have hpt := measurable_coordinatePoint hκ hb ha
  have hfm : Measurable fun g => (β g : ℂ) * Ψ g :=
    (Complex.measurable_ofReal.comp (measurable_coe_nnreal_real.comp hβm)).mul hΨm
  have hG : Integrable (fun g => (β g : ℂ) * Ψ g) μG :=
    (integrable_mul_iff hκ hb ha hX hε hβm hβ hΨm hΨ).2 hint
  have hprod : Integrable ((fun g => (β g : ℂ) * Ψ g) ∘ coordinatePoint κ b a) (ν.prod μZ) := by
    rw [hX] at hG
    exact (integrable_map_measure hfm.aestronglyMeasurable hpt.aemeasurable).1 hG
  rw [hX, integral_map hpt.aemeasurable hfm.aestronglyMeasurable, integral_prod (fun q : (K × X) × Z =>
    (β (coordinatePoint κ b a q) : ℂ) * Ψ (coordinatePoint κ b a q)) hprod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  have hpz : ∀ z, coordinatePoint κ b a (p, z) = a z * (b p.2 * κ p.1) := fun z => by
    simp only [coordinatePoint, mul_assoc]
  simp only [hpz, hΨ]
  have hval : ∫ z, (β (a z * (b p.2 * κ p.1)) : ℂ) * ((ε z : ℂ) * Ψ (b p.2 * κ p.1)) ∂μZ =
      (∫ z, ((ε z * β (a z * (b p.2 * κ p.1)) : ℝ≥0) : ℝ) ∂μZ : ℝ) * Ψ (b p.2 * κ p.1) := by
    rw [← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [NNReal.coe_mul, Complex.ofReal_mul]
    ring
  rw [hval]
  have hone : ∫ z, ((ε z * β (a z * (b p.2 * κ p.1)) : ℝ≥0) : ℝ) ∂μZ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => by positivity)
      (by fun_prop (disch := measurability))]
    · simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
      rw [hβ]
      simp
  rw [hone]
  simp

omit hκ hb ha hX hε hβm hβ hΨm hΨ in
/-- **Coordinate exchange.** Two coordinate systems `a(z) b(x) κ(k)` and `a(z) c(y) κ(k)` with
the same `a` and the same image measure `μG`, a weight `β` with `∫ ε(z) β(a(z) g) dz = 1`, and a
function `Ψ` covariant under `a` through `ε`: the integrals of `Ψ` in the two coordinate systems
agree, and integrability passes from the first to the second. -/
theorem integral_exchange {Y : Type*} [MeasurableSpace Y] {c : Y → G} (hc : Measurable c)
    {ν' : Measure (K × Y)} [SFinite ν']
    (hκ : Measurable κ) (hb : Measurable b) (ha : Measurable a)
    (hX : μG = (ν.prod μZ).map (coordinatePoint κ b a))
    (hY : μG = (ν'.prod μZ).map (coordinatePoint κ c a))
    (hε : Measurable ε) (hβm : Measurable β) (hβ : ∀ g, ∫⁻ z, (ε z : ℝ≥0∞) * β (a z * g) ∂μZ = 1)
    (hΨm : Measurable Ψ) (hΨ : ∀ z g, Ψ (a z * g) = (ε z : ℂ) * Ψ g)
    (hint : Integrable (fun p : K × X => Ψ (b p.2 * κ p.1)) ν) :
    Integrable (fun q : K × Y => Ψ (c q.2 * κ q.1)) ν' ∧
      ∫ p : K × X, Ψ (b p.2 * κ p.1) ∂ν = ∫ q : K × Y, Ψ (c q.2 * κ q.1) ∂ν' := by
  have hG := (integrable_mul_iff hκ hb ha hX hε hβm hβ hΨm hΨ).2 hint
  have hint' := (integrable_mul_iff hκ hc ha hY hε hβm hβ hΨm hΨ).1 hG
  refine ⟨hint', ?_⟩
  rw [← integral_mul_eq hκ hb ha hX hε hβm hβ hΨm hΨ hint,
    integral_mul_eq hκ hc ha hY hε hβm hβ hΨm hΨ hint']

end Langlands.Archimedean.CoordinateIwasawaExchange
