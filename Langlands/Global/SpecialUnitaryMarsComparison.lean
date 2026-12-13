import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Fourier coefficients in the comparison of unitary volumes -/

noncomputable section

open MeasureTheory Filter Topology

set_option autoImplicit false

namespace Langlands.Global.WeilSiegel

variable {I A : Type*} [Countable I] [AddCommGroup A] [MeasurableSpace A] [MeasurableAdd A]

/-- Expansion in the characters of the parameter of quadratic modulations.
In the application, the coefficients are differences of fiber integrals. -/
def fiberSeries (χ : I → AddChar A Circle) (c : I → ℂ) (a : A) : ℂ :=
  ∑' i, c i * (χ i a : ℂ)

variable (μ : Measure A) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (χ : I → AddChar A Circle) (hinj : Function.Injective χ)
    (hmeas : ∀ i, Measurable fun a => (χ i a : ℂ))

omit [Countable I] [IsProbabilityMeasure μ] in
include hinj in
private theorem integral_div_char_ne {i j : I} (hne : j ≠ i) (z : ℂ) :
    ∫ a, z * (χ j a : ℂ) / χ i a ∂μ = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, χ j b ≠ χ i b := by
    by_contra! h
    exact hne (hinj (by ext b; rw [h b]))
  let f := fun a => z * (χ j a : ℂ) / χ i a
  have htrans : ∀ a, f (b + a) = ((χ j b : ℂ) / χ i b) * f a := by
    intro a
    simp only [f, AddChar.map_add_eq_mul, Circle.coe_mul, div_eq_mul_inv, mul_inv_rev]
    ac_rfl
  have h := integral_add_left_eq_self (μ := μ) f b
  simp_rw [htrans, integral_const_mul] at h
  change (∫ a, f a ∂μ) = 0
  by_contra hne
  apply hb
  apply Circle.coe_injective
  apply (div_eq_one_iff_eq (Circle.coe_ne_zero _)).mp
  exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)

include hinj hmeas in
theorem integral_fiberSeries_div_char (c : I → ℂ) (hc : Summable fun i => ‖c i‖) (i : I) :
    (∫ a, fiberSeries χ c a / (χ i a : ℂ) ∂μ) = c i := by
  let F : I → A → ℂ := fun j a => c j * (χ j a : ℂ) / χ i a
  have hn : ∀ j a, ‖F j a‖ = ‖c j‖ := by simp [F]
  have hF : ∀ j, Integrable (F j) μ := by
    intro j
    refine Integrable.mono' (integrable_const ‖c j‖)
      (((measurable_const.mul (hmeas j)).div (hmeas i)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun a => (hn j a).le
  have hs : Summable fun j => ∫ a, ‖F j a‖ ∂μ := by simpa [hn] using hc
  simp only [fiberSeries, ← tsum_div_const]
  rw [← integral_tsum_of_summable_integral_norm hF hs, tsum_eq_single i]
  · simp [F]
  · exact fun j hj => integral_div_char_ne μ χ hinj hj (c j)

include μ hinj hmeas in
theorem norm_coeff_le (c : I → ℂ) (hc : Summable fun i => ‖c i‖) (i : I)
    {M : ℝ} (hM : ∀ a, ‖fiberSeries χ c a‖ ≤ M) : ‖c i‖ ≤ M := by
  rw [← integral_fiberSeries_div_char μ χ hinj hmeas c hc i]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun a => fiberSeries χ c a / (χ i a : ℂ)) (C := M)
    (ae_of_all _ fun a => by simpa [norm_div] using hM a)

include μ hinj hmeas in
/-- A bounded family of modulated discrepancies cannot have a coefficient
whose rescaling converges to a nonzero multiple of the mass difference. -/
theorem mass_eq_of_dilations {T : Type*} {l : Filter T} [l.NeBot]
    (c : T → I → ℂ) (hc : ∀ t, Summable fun i => ‖c t i‖)
    {M : ℝ} (hM : ∀ t a, ‖fiberSeries χ (c t) a‖ ≤ M)
    (i : I) {r F : T → ℂ} {F₀ : ℂ} {v w : ℝ}
    (hr : Tendsto r l (𝓝 0)) (hF : Tendsto F l (𝓝 F₀)) (hne : F₀ ≠ 0)
    (hscale : ∀ᶠ t in l, r t * c t i = ((v : ℂ) - w) * F t) : v = w := by
  have hz : Tendsto (fun t => r t * c t i) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_)
      (show Tendsto (fun t => ‖r t‖ * M) l (𝓝 0) by simpa using hr.norm.mul_const M)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_le μ χ hinj hmeas _ (hc t) i (hM t))
      (norm_nonneg _)
  have h := tendsto_nhds_unique (hz.congr' hscale) (hF.const_mul ((v : ℂ) - w))
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right hne))

end Langlands.Global.WeilSiegel
