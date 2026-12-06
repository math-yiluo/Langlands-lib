import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Detecting the value on a compact maximum locus by polynomial moments -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Analysis

open MeasureTheory ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

variable (μ : Measure X) [IsFiniteMeasure μ]

private theorem integrable_continuous {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private theorem real_integrals_eq_zero
    (h g : C(X, ℝ)) (hI : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ n : ℕ, ∫ x, h x ^ n * g x ∂μ = 0)
    (φ : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∫ x, φ ⟨h x, hI x⟩ * g x ∂μ = 0 := by
  let e : C(X, Set.Icc (0 : ℝ) 1) := ⟨fun x => ⟨h x, hI x⟩, h.continuous.subtype_mk _⟩
  let Φ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun f => ∫ x, (f.comp e * g) x ∂μ
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun f : C(Set.Icc (0 : ℝ) 1, ℝ) => f.comp e * g :=
      (ContinuousMap.compRightAlgHom_continuous ℝ ℝ e).mul continuous_const
    have h2 : Continuous fun F : Lp ℝ 1 μ => ∫ x, F x ∂μ := continuous_integral
    have h3 := (ContinuousMap.toLp (E := ℝ) 1 μ ℝ).continuous
    have hcomp : Φ = (fun F : Lp ℝ 1 μ => ∫ x, F x ∂μ) ∘
        (ContinuousMap.toLp (E := ℝ) 1 μ ℝ) ∘ (fun f => f.comp e * g) := by
      funext f
      simp only [Function.comp_apply, Φ]
      exact (integral_congr_ae (ContinuousMap.coeFn_toLp (E := ℝ) (p := 1) (𝕜 := ℝ) μ
        (f.comp e * g))).symm
    rw [hcomp]
    exact h2.comp (h3.comp h1)
  have hpoly (p : Polynomial ℝ) : ∫ x, p.eval (h x) * g x ∂μ = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, add_mul]
      rw [integral_add, hp, hq, add_zero]
      · exact integrable_continuous μ ((p.continuous.comp h.continuous).mul g.continuous)
      · exact integrable_continuous μ ((q.continuous.comp h.continuous).mul g.continuous)
    | monomial n c =>
      simp only [Polynomial.eval_monomial, mul_assoc]
      rw [integral_const_mul, hm, mul_zero]
  have hsub : (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ⊆
      {f | Φ f = 0} := by
    rw [polynomialFunctions_coe]
    rintro f ⟨p, rfl⟩
    exact hpoly p
  have hclosed : IsClosed {f | Φ f = 0} := isClosed_eq hΦ continuous_const
  have hmem : φ ∈ closure (polynomialFunctions (Set.Icc (0 : ℝ) 1) :
      Set C(Set.Icc (0 : ℝ) 1, ℝ)) := continuousMap_mem_polynomialFunctions_closure 0 1 φ
  exact closure_minimal hsub hclosed hmem

variable [Measure.IsOpenPosMeasure μ]

/-- If all moments of a continuous real function against powers of a
continuous `[0,1]`-valued function vanish, its common value on the
maximum locus is zero. -/
theorem eq_zero_of_peak_moments (h g : C(X, ℝ))
    (hI : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : X) (h₀ : h x₀ = 1) (hg : ∀ x, h x = 1 → g x = g x₀)
    (hm : ∀ n : ℕ, ∫ x, h x ^ n * g x ∂μ = 0) : g x₀ = 0 := by
  by_contra hn
  let G : C(X, ℝ) := g x₀ • g
  have hG₀ : 0 < G x₀ := mul_self_pos.mpr hn
  have hG (x : X) (hx : h x = 1) : G x = G x₀ :=
    congrArg (g x₀ * ·) (hg x hx)
  have hmG (n : ℕ) : ∫ x, h x ^ n * G x ∂μ = 0 := by
    have he (x : X) : h x ^ n * G x = g x₀ * (h x ^ n * g x) := by
      change h x ^ n * (g x₀ * g x) = _
      ring
    simp_rw [he, integral_const_mul, hm n, mul_zero]
  let B : Set X := {x | G x ≤ 0}
  have hB : IsCompact B := (isClosed_le G.continuous continuous_const).isCompact
  obtain ⟨b, hb, hpos⟩ : ∃ b : ℝ, b < 1 ∧ ∀ x, b < h x → 0 < G x := by
    by_cases hne : B.Nonempty
    · obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn hne h.continuous.continuousOn
      have hlt : h x < 1 := lt_of_le_of_ne (hI x).2 fun hh =>
        (not_lt_of_ge (show G x ≤ 0 from hx)) (hG x hh ▸ hG₀)
      exact ⟨h x, hlt, fun y hy => lt_of_not_ge fun hy' => (not_lt_of_ge (hmax hy')) hy⟩
    · exact ⟨0, zero_lt_one, fun x _ => lt_of_not_ge fun hx => hne ⟨x, hx⟩⟩
  let φ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t => max (t.val - b) 0, (continuous_subtype_val.sub continuous_const).max continuous_const⟩
  have hnonneg (x : X) : 0 ≤ φ ⟨h x, hI x⟩ * G x := by
    change 0 ≤ max (h x - b) 0 * G x
    by_cases hh : b < h x
    · exact mul_nonneg (le_max_right _ _) (hpos x hh).le
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hh)), zero_mul]
  have hcont : Continuous fun x => φ ⟨h x, hI x⟩ * G x :=
    (φ.continuous.comp (h.continuous.subtype_mk _)).mul G.continuous
  have hstrict : φ ⟨h x₀, hI x₀⟩ * G x₀ ≠ 0 := by
    change max (h x₀ - b) 0 * G x₀ ≠ 0
    rw [h₀]
    exact (mul_pos (lt_of_lt_of_le (sub_pos.mpr hb) (le_max_left _ _)) hG₀).ne'
  exact (integral_pos_of_integrable_nonneg_nonzero hcont (integrable_continuous μ hcont)
    hnonneg hstrict).ne' (real_integrals_eq_zero μ h G hI hmG φ)

/-- The compact maximum-locus moment criterion for a complex-valued test
function. The moments use the real height embedded in `ℂ`. -/
theorem complex_eq_zero_of_peak_moments (h : C(X, ℝ)) (g : C(X, ℂ))
    (hI : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1)
    (x₀ : X) (h₀ : h x₀ = 1) (hg : ∀ x, h x = 1 → g x = g x₀)
    (hm : ∀ n : ℕ, ∫ x, (↑(h x ^ n) : ℂ) * g x ∂μ = 0) : g x₀ = 0 := by
  let gRe : C(X, ℝ) := ⟨fun x => (g x).re, Complex.continuous_re.comp g.continuous⟩
  let gIm : C(X, ℝ) := ⟨fun x => (g x).im, Complex.continuous_im.comp g.continuous⟩
  have hi (n : ℕ) : Integrable (fun x => (↑(h x ^ n) : ℂ) * g x) μ :=
    integrable_continuous μ
      ((Complex.continuous_ofReal.comp (h.continuous.pow n)).mul g.continuous)
  apply Complex.ext
  · apply eq_zero_of_peak_moments μ h gRe hI x₀ h₀
      (fun x hx => congrArg Complex.re (hg x hx))
    intro n
    have hr := integral_re (hi n)
    rw [hm n] at hr
    simpa only [gRe, coe_mk, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using hr
  · apply eq_zero_of_peak_moments μ h gIm hI x₀ h₀
      (fun x hx => congrArg Complex.im (hg x hx))
    intro n
    have hr := integral_im (hi n)
    rw [hm n] at hr
    simpa only [gIm, coe_mk, RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.zero_im] using hr

end Langlands.Analysis
