import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Orders of zeros bounded along a vertical line

For entire functions `f` and `D = (z - z₀)^m D₁` of one complex variable, a bound
`|f(z₀ + iy)| ≤ K |D(z₀ + iy)|` for small `y ≠ 0` forces `f` to vanish to order at least `m`
at `z₀`: `f = (z - z₀)^m f₁` with `f₁` entire. See the paired Markdown.
-/

noncomputable section

open Filter Topology Complex

namespace Langlands.NormalizedIntertwining.Archimedean

/-- An entire function vanishing near one point vanishes everywhere. -/
theorem eq_zero_of_eventually_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, f z = 0) (z : ℂ) : f z = 0 :=
  AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun w _ => hf.analyticAt w)
    isPreconnected_univ (Set.mem_univ z₀) h (Set.mem_univ z)

/-- An entire function that does not vanish identically is, near any point `z₀`, a power of
`z - z₀` times a function analytic and nonzero at `z₀`. -/
theorem exists_order_factor {D : ℂ → ℂ} (hD : Differentiable ℂ D) (hne : ∃ z, D z ≠ 0)
    (z₀ : ℂ) : ∃ (m : ℕ) (g : ℂ → ℂ), AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, D z = (z - z₀) ^ m • g z := by
  have hfin : analyticOrderAt D z₀ ≠ ⊤ := by
    intro htop
    obtain ⟨z, hz⟩ := hne
    exact hz (eq_zero_of_eventually_eq_zero hD (analyticOrderAt_eq_top.mp htop) z)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨g, hg, hg0, hfac⟩ := (hD.analyticAt z₀).analyticOrderAt_eq_natCast.mp hm.symm
  exact ⟨m, g, hg, hg0, hfac⟩

/-- A local factorization `f = (z - z₀)^m g` of an entire function `f`, with `g` analytic at
`z₀`, is global: `f = (z - z₀)^m f₁` with `f₁` entire and `f₁(z₀) = g(z₀)`. -/
theorem exists_entire_quotient {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} {m : ℕ}
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z₀) (hfac : ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ m • g z) :
    ∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧ f₁ z₀ = g z₀ ∧ ∀ z, f z = (z - z₀) ^ m * f₁ z := by
  classical
  let f₁ : ℂ → ℂ := fun z => if z = z₀ then g z₀ else f z / (z - z₀) ^ m
  have heq : ∀ z, f z = (z - z₀) ^ m * f₁ z := by
    intro z
    by_cases hz : z = z₀
    · rw [hz]
      simp only [f₁, ↓reduceIte]
      rw [hfac.self_of_nhds, smul_eq_mul]
    · simp only [f₁, hz, ↓reduceIte]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  refine ⟨f₁, ?_, by simp [f₁], heq⟩
  intro z
  by_cases hz : z = z₀
  · rw [hz]
    have hev : f₁ =ᶠ[𝓝 z₀] g := by
      filter_upwards [hfac] with w hw
      by_cases hwz : w = z₀
      · rw [hwz]
        simp [f₁]
      · simp only [f₁, hwz, ↓reduceIte]
        rw [hw, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hwz))]
    exact hg.differentiableAt.congr_of_eventuallyEq hev
  · have hev : f₁ =ᶠ[𝓝 z] fun w => f w / (w - z₀) ^ m := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [f₁, hw]
    exact ((hf z).div ((differentiableAt_id.sub_const z₀).pow m)
      (pow_ne_zero _ (sub_ne_zero.mpr hz))).congr_of_eventuallyEq hev

theorem tendsto_vertical (z₀ : ℂ) :
    Tendsto (fun y : ℝ => z₀ + (y : ℂ) * I) (𝓝[≠] 0) (𝓝 z₀) := by
  have hc : Continuous fun y : ℝ => z₀ + (y : ℂ) * I := by fun_prop
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_vertical_punctured (z₀ : ℂ) :
    Tendsto (fun y : ℝ => z₀ + (y : ℂ) * I) (𝓝[≠] 0) (𝓝[≠] z₀) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_vertical z₀) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, mul_eq_zero,
    Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false]
  exact hy

/-- A nonzero entire function does not vanish at the points `z₀ + iy` for small `y ≠ 0`. -/
theorem eventually_vertical_ne_zero {D : ℂ → ℂ} (hD : Differentiable ℂ D) (hne : ∃ z, D z ≠ 0)
    (z₀ : ℂ) : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ), D (z₀ + (y : ℂ) * I) ≠ 0 := by
  rcases (hD.analyticAt z₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · obtain ⟨z, hz⟩ := hne
    exact absurd (eq_zero_of_eventually_eq_zero hD h z) hz
  · exact (tendsto_vertical_punctured z₀).eventually h

/-- If `D = (z - z₀)^m D₁` and `|f(z₀ + iy)| ≤ K |D(z₀ + iy)|` for small `y ≠ 0`, then the
entire function `f` is `(z - z₀)^m f₁` with `f₁` entire. -/
theorem exists_entire_quotient_of_vertical_bound {f D D₁ : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hD₁ : Continuous D₁) {z₀ : ℂ} {m : ℕ} (hD : ∀ z, D z = (z - z₀) ^ m * D₁ z) {K : ℝ}
    (hbound : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ), ‖f (z₀ + (y : ℂ) * I)‖ ≤ K * ‖D (z₀ + (y : ℂ) * I)‖) :
    ∃ f₁ : ℂ → ℂ, Differentiable ℂ f₁ ∧ ∀ z, f z = (z - z₀) ^ m * f₁ z := by
  by_cases htop : analyticOrderAt f z₀ = ⊤
  · have hz := eq_zero_of_eventually_eq_zero hf (analyticOrderAt_eq_top.mp htop)
    exact ⟨0, differentiable_const 0, fun z => by simp [hz z]⟩
  obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨g, hg, hg0, hfac⟩ := (hf.analyticAt z₀).analyticOrderAt_eq_natCast.mp hp.symm
  by_cases hpm : m ≤ p
  · have hg' : AnalyticAt ℂ (fun z => (z - z₀) ^ (p - m) • g z) z₀ := by
      simp only [smul_eq_mul]
      exact ((analyticAt_id.sub analyticAt_const).pow _).mul hg
    obtain ⟨f₁, hf₁, -, hfac₁⟩ := exists_entire_quotient hf hg' (by
      filter_upwards [hfac] with z hz
      rw [hz, smul_smul, ← pow_add, Nat.add_sub_cancel' hpm])
    exact ⟨f₁, hf₁, hfac₁⟩
  · exfalso
    push Not at hpm
    have hev := (tendsto_vertical z₀).eventually hfac
    have hle : ∀ᶠ y : ℝ in 𝓝[≠] (0 : ℝ),
        ‖g (z₀ + (y : ℂ) * I)‖ ≤ K * |y| ^ (m - p) * ‖D₁ (z₀ + (y : ℂ) * I)‖ := by
      filter_upwards [hev, hbound, self_mem_nhdsWithin] with y h1 h2 hy
      have hy' : 0 < |y| := abs_pos.mpr hy
      rw [h1, hD] at h2
      simp only [add_sub_cancel_left, norm_smul, norm_mul, norm_pow, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at h2
      have hsplit : |y| ^ m = |y| ^ p * |y| ^ (m - p) := by
        rw [← pow_add, Nat.add_sub_cancel' hpm.le]
      rw [hsplit] at h2
      have hpos : 0 < |y| ^ p := pow_pos hy' p
      have h3 : |y| ^ p * ‖g (z₀ + (y : ℂ) * I)‖ ≤
          |y| ^ p * (K * |y| ^ (m - p) * ‖D₁ (z₀ + (y : ℂ) * I)‖) := by
        calc _ ≤ K * (|y| ^ p * |y| ^ (m - p) * ‖D₁ (z₀ + (y : ℂ) * I)‖) := h2
          _ = _ := by ring
      exact le_of_mul_le_mul_left h3 hpos
    have hl : Tendsto (fun y : ℝ => ‖g (z₀ + (y : ℂ) * I)‖) (𝓝[≠] 0) (𝓝 ‖g z₀‖) :=
      ((continuous_norm.tendsto _).comp (hg.continuousAt.tendsto.comp (tendsto_vertical z₀)))
    have hr : Tendsto (fun y : ℝ => K * |y| ^ (m - p) * ‖D₁ (z₀ + (y : ℂ) * I)‖) (𝓝[≠] 0)
        (𝓝 0) := by
      have hc : Continuous fun y : ℝ => K * |y| ^ (m - p) * ‖D₁ (z₀ + (y : ℂ) * I)‖ := by
        fun_prop
      have h0 : K * |(0 : ℝ)| ^ (m - p) * ‖D₁ (z₀ + ((0 : ℝ) : ℂ) * I)‖ = 0 := by
        rw [abs_zero, zero_pow (by omega), mul_zero, zero_mul]
      have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      rwa [h0] at h1
    have := le_of_tendsto_of_tendsto hl hr hle
    exact hg0 (norm_le_zero_iff.mp this)

end Langlands.NormalizedIntertwining.Archimedean
