import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Averaging a lattice truncation inside an orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Truncation
open MeasureTheory
open scoped ENNReal

variable (Γ : Type*) [AddGroup Γ] {V : Type*} [AddAction Γ V]

/-- Number of translates in the specified body, as an extended nonnegative real. -/
def hits (P : Set V) (ξ : V) : ℝ≥0∞ := ∑' γ : Γ, P.indicator 1 (γ +ᵥ ξ)

/-- Real truncation weight. In the finite-volume setting the hit count is finite
almost everywhere on any fundamental domain. -/
def weight (P : Set V) (ξ : V) : ℝ := (hits Γ P ξ).toReal

variable [Countable Γ] [MeasurableSpace V] [MeasurableConstVAdd Γ V]
  {X : Type*} [MeasurableSpace X] {P : X → Set V}

theorem measurable_weight (hP : MeasurableSet {p : X × V | p.2 ∈ P p.1}) :
    Measurable (fun p : X × V => weight Γ (P p.1) p.2) := by
  apply Measurable.ennreal_toReal
  apply Measurable.tsum
  intro γ
  have hm : MeasurableSet {p : X × V | γ +ᵥ p.2 ∈ P p.1} :=
    (measurable_fst.prodMk ((measurable_const_vadd γ).comp measurable_snd)) hP
  exact (measurable_const (a := (1 : ℝ≥0∞))).indicator hm

variable {Γ} {μ : Measure V} [VAddInvariantMeasure Γ V μ] {D : Set V}
  (hD : IsAddFundamentalDomain Γ D μ) {B : Set V}
include hD

/-- Unfold the nonnegative count before passing to real values. -/
theorem lintegral_hits (hB : MeasurableSet B) :
    ∫⁻ ξ in D, hits Γ B ξ ∂μ = μ B := by
  unfold hits
  rw [lintegral_tsum (f := fun γ : Γ => fun ξ : V => B.indicator (1 : V → ℝ≥0∞) (γ +ᵥ ξ))
    (fun γ => ((measurable_one.indicator hB).comp (measurable_const_vadd γ)).aemeasurable)]
  exact (hD.lintegral_eq_tsum'' (B.indicator 1)).symm.trans (lintegral_indicator_one hB)

theorem average (hB : MeasurableSet B) (hb : μ B ≠ ∞) :
    Integrable (weight Γ B) (μ.restrict D) ∧ (∫ ξ in D, weight Γ B ξ ∂μ) = μ.real B := by
  have hm : Measurable (hits Γ B) := Measurable.tsum fun γ =>
    (measurable_one.indicator hB).comp (measurable_const_vadd γ)
  have hn := (lintegral_hits hD hB).trans_ne hb
  refine ⟨integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn, ?_⟩
  exact (integral_toReal hm.aemeasurable (ae_lt_top hm hn)).trans
    (congrArg ENNReal.toReal (lintegral_hits hD hB))

variable [SFinite μ] {ν : Measure X} [SFinite ν] {f : X → ℂ}

/-- Fubini for the moving truncation. Absolute integrability is required only
for the final volume-weighted density. -/
theorem integral_average (hP : MeasurableSet {p : X × V | p.2 ∈ P p.1})
    (hp : ∀ t, μ (P t) ≠ ∞) (hf : Measurable f)
    (hi : Integrable (fun t => (μ.real (P t) : ℂ) * f t) ν) :
    Integrable (fun ξ => ∫ t, (weight Γ (P t) ξ : ℂ) * f t ∂ν) (μ.restrict D) ∧
    (∫ ξ in D, ∫ t, (weight Γ (P t) ξ : ℂ) * f t ∂ν ∂μ) =
      ∫ t, (μ.real (P t) : ℂ) * f t ∂ν := by
  have h (t : X) := average hD (B := P t)
    ((measurable_const (a := t)).prodMk measurable_id hP) (hp t)
  have hj : Integrable (fun p : X × V => (weight Γ (P p.1) p.2 : ℂ) * f p.1)
      (ν.prod (μ.restrict D)) := by
    have hm := Complex.continuous_ofReal.measurable.comp (measurable_weight Γ hP)
    apply (integrable_prod_iff ((hm.mul (hf.comp measurable_fst)).aestronglyMeasurable)).mpr
    refine ⟨Filter.Eventually.of_forall fun t => (h t).1.ofReal.mul_const (f t), ?_⟩
    refine hi.norm.congr (Filter.Eventually.of_forall fun t => ?_)
    have hw (ξ : V) : 0 ≤ weight Γ (P t) ξ := ENNReal.toReal_nonneg
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hw _),
      abs_of_nonneg measureReal_nonneg, integral_mul_const, (h t).2]
  refine ⟨hj.integral_prod_right, ?_⟩
  rw [← integral_integral_swap (f := fun t ξ => (weight Γ (P t) ξ : ℂ) * f t) hj]
  simp only [integral_mul_const, integral_complex_ofReal, (h _).2]

end Langlands.Endoscopy.Weighted.Truncation
