import Langlands.Global.QuadraticPhasePoisson
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination

/-! # Autocorrelation of a quadratic phase integral -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace Langlands.Global.WeilSiegel

variable {X : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X)
    (b : X → X → Circle) (f : X → ℂ)

/-- The ambiguity function in the convention of the positive Fourier transform. -/
def phaseAmbiguity (z w : X) : ℂ :=
  ∫ x, conj (f x) * f (x + z) * conj (b x w : ℂ) ∂μ

/-- An envelope independent of the modulation variable. -/
def phaseOverlap (z : X) : ℝ := ∫ x, ‖f x‖ * ‖f (x + z)‖ ∂μ

theorem norm_phaseAmbiguity_le (z w : X) : ‖phaseAmbiguity μ b f z w‖ ≤ phaseOverlap μ f z := by
  unfold phaseAmbiguity phaseOverlap
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp

variable [SFinite μ]

/-- Fourier inversion exchanges the displacement and modulation variables
in the overlap bound. -/
theorem norm_phaseAmbiguity_le_fourier (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)
    (hm : Measurable fun p : X × X => (b p.1 p.2 : ℂ))
    (hfm : Measurable f) (hf : Integrable f μ)
    (hFm : Measurable (phaseFourier μ b f)) (hF : Integrable (phaseFourier μ b f) μ)
    (hinv : ∀ x, (∫ y, phaseFourier μ b f y * conj (b x y : ℂ) ∂μ) = f x)
    (z w : X) : ‖phaseAmbiguity μ b f z w‖ ≤ phaseOverlap μ (phaseFourier μ b f) w := by
  let F := phaseFourier μ b f
  let g := fun x y => conj (f x) * (F y * conj (b (x + z) y : ℂ)) * conj (b x w : ℂ)
  have he (x : X) : (∫ y, g x y ∂μ) = conj (f x) * f (x + z) * conj (b x w : ℂ) := by
    unfold g F
    rw [integral_mul_const, integral_const_mul, hinv]
  have he' (y : X) : (∫ x, g x y ∂μ) = F y * conj (b z y : ℂ) * conj (F (y + w)) := by
    unfold F phaseFourier
    rw [← integral_conj, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [g, F, phaseFourier, hb', hb, Circle.coe_mul, map_mul]
      ring
  have hg : Integrable (Function.uncurry g) (μ.prod μ) := by
    have hm₁ : Measurable fun p : X × X => (b (p.1 + z) p.2 : ℂ) := by
      simp only [hb', Circle.coe_mul]
      exact hm.mul (hm.comp (measurable_const.prodMk measurable_snd))
    have hm₂ : Measurable fun p : X × X => (b p.1 w : ℂ) :=
      hm.comp (measurable_fst.prodMk measurable_const)
    apply (hf.norm.mul_prod hF.norm).mono'
    · have hconj := Complex.continuous_conj.measurable
      exact (((hconj.comp (hfm.comp measurable_fst)).mul ((hFm.comp measurable_snd).mul
        (hconj.comp hm₁))).mul (hconj.comp hm₂)).aestronglyMeasurable
    · exact ae_of_all _ fun p => by simp [Function.uncurry, g, F]
  unfold phaseAmbiguity phaseOverlap
  simp_rw [← he]
  rw [integral_integral_swap hg]
  simp_rw [he']
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [F]

variable [MeasurableAdd₂ X] [μ.IsAddLeftInvariant]

/-- Squaring the integral of a test against an inverse quadratic phase
reduces the estimate to the ambiguity function on the polar graph. -/
theorem norm_quadratic_integral_sq_le (q : X → Circle) (T : X → X)
    (hq : ∀ x z, q (x + z) = q x * q z * b x (T z))
    (hqm : Measurable fun x => (q x : ℂ)) (hfm : Measurable f) (hf : Integrable f μ) :
    Integrable (fun z => ‖phaseAmbiguity μ b f z (T z)‖) μ ∧
    ‖∫ x, f x * (((q x)⁻¹ : Circle) : ℂ) ∂μ‖ ^ 2 ≤
      ∫ z, ‖phaseAmbiguity μ b f z (T z)‖ ∂μ := by
  let g := fun x => f x * (((q x)⁻¹ : Circle) : ℂ)
  have hgm : Measurable g := hfm.mul hqm.inv
  have hg : Integrable g μ := hf.norm.mono' hgm.aestronglyMeasurable
    (ae_of_all _ fun x => by simp [g])
  have hc : Integrable (fun x => conj (g x)) μ := hg.norm.mono'
    (Complex.continuous_conj.measurable.comp hgm).aestronglyMeasurable (ae_of_all _ fun x => by simp)
  let H := fun z x => conj (g x) * g (x + z)
  have hH : Integrable (Function.uncurry H) (μ.prod μ) :=
    (measurePreserving_prod_add_swap μ μ).integrable_comp_of_integrable (hc.mul_prod hg)
  have he (z) : (∫ x, H z x ∂μ) = phaseAmbiguity μ b f z (T z) * conj (q z : ℂ) := by
    unfold phaseAmbiguity
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [H, g, hq, Circle.coe_inv_eq_conj, Circle.coe_mul, map_mul,
        starRingEnd_self_apply]
      have hu : (q x : ℂ) * conj (q x : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      linear_combination conj (f x) * f (x + z) * conj (b x (T z) : ℂ) * conj (q z : ℂ) * hu
  have hn (z) : ‖∫ x, H z x ∂μ‖ = ‖phaseAmbiguity μ b f z (T z)‖ := by rw [he]; simp
  simp_rw [← hn]
  refine ⟨hH.integral_prod_left.norm, le_trans ?_ (norm_integral_le_integral_norm _)⟩
  rw [integral_integral_swap hH]
  unfold H
  simp_rw [integral_const_mul, integral_add_left_eq_self g]
  rw [integral_mul_const, integral_conj, norm_mul, RCLike.norm_conj, sq]

end Langlands.Global.WeilSiegel
