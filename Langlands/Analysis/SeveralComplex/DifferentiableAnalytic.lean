import Langlands.Analysis.FactorialDerivativeAnalyticity
import Langlands.Analysis.HolomorphicContDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-! # Complex differentiable functions of several variables are analytic

A function on an open subset of a finite-dimensional complex normed space that is complex
differentiable there is complex analytic there. The proof bounds the iterated complex
derivatives by Cauchy estimates along complex lines and applies the factorial criterion
`Langlands.Analysis.hasFPowerSeriesOnBall_realTaylorSeries_of_iteratedFDeriv_le_factorial`
to the underlying real function. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Metric
open scoped ContDiff Nat

namespace Langlands.Analysis.SeveralComplex

section Line

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Cauchy estimate along a complex line.** If `g` is complex differentiable on an open set
containing the closed ball of radius `ρ` about `y` and bounded by `M` there, then
`‖g'(y) v‖ ≤ M ‖v‖ / ρ`. -/
theorem norm_fderiv_apply_le_of_closedBall {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {y : E} {ρ M : ℝ} (hρ : 0 < ρ)
    (hball : closedBall y ρ ⊆ U) (hM : ∀ w ∈ closedBall y ρ, ‖g w‖ ≤ M) (v : E) :
    ‖fderiv ℂ g y v‖ ≤ M * ‖v‖ / ρ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R : ℝ := ρ / ‖v‖ with hRdef
  have hR : 0 < R := div_pos hρ hvpos
  have hmaps : ∀ t : ℂ, t ∈ closedBall (0 : ℂ) R → y + t • v ∈ closedBall y ρ := by
    intro t ht
    rw [mem_closedBall, dist_zero_right] at ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖v‖ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right ht hvpos.le
      _ = ρ := by rw [hRdef]; field_simp
  have hline : ∀ t : ℂ, HasDerivAt (fun s : ℂ => y + s • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hdiff : ∀ t ∈ closedBall (0 : ℂ) R,
      DifferentiableAt ℂ (fun s : ℂ => g (y + s • v)) t := by
    intro t ht
    have hgt : DifferentiableAt ℂ g (y + t • v) :=
      hg.differentiableAt (hU.mem_nhds (hball (hmaps t ht)))
    exact hgt.comp t (hline t).differentiableAt
  have hd : DiffContOnCl ℂ (fun s : ℂ => g (y + s • v)) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    exact fun t ht => (hdiff t ht).differentiableWithinAt
  have hderiv : deriv (fun s : ℂ => g (y + s • v)) 0 = fderiv ℂ g y v := by
    have hgy : DifferentiableAt ℂ g y :=
      hg.differentiableAt (hU.mem_nhds (hball (mem_closedBall_self hρ.le)))
    have h0 : HasFDerivAt g (fderiv ℂ g y) ((fun s : ℂ => y + s • v) 0) := by
      simpa using hgy.hasFDerivAt
    exact (h0.comp_hasDerivAt (0 : ℂ) (hline 0)).deriv
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd
    (fun t ht => hM _ (hmaps t (sphere_subset_closedBall ht)))
  rw [hderiv] at hC
  calc ‖fderiv ℂ g y v‖ ≤ M / R := hC
    _ = M * ‖v‖ / ρ := by rw [hRdef]; field_simp

end Line

universe u

section Iterated

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **Iterated Cauchy estimates.** If `f` is complex differentiable on an open set containing
the closed ball of radius `s` about `y` and bounded by `M` there, then the `k`-th iterated complex
derivative satisfies `‖D^k f(y)(v₁, …, v_k)‖ ≤ M (k / s)^k ∏ ‖vᵢ‖`. -/
theorem norm_iteratedFDeriv_apply_le {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    ∀ (y : E) (s M : ℝ), 0 < s → closedBall y s ⊆ U → (∀ w ∈ closedBall y s, ‖f w‖ ≤ M) →
      ∀ v : Fin k → E, ‖iteratedFDeriv ℂ k f y v‖ ≤ M * ((k : ℝ) / s) ^ k * ∏ i, ‖v i‖ := by
  have hcd : ContDiffOn ℂ ∞ f U := contDiffOn_of_differentiableOn hU hf
  induction k with
  | zero =>
    intro y s M hs _ hM v
    simpa [iteratedFDeriv_zero_apply] using hM y (mem_closedBall_self hs.le)
  | succ k ih =>
    intro y s M hs hb hM v
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self hs.le))
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    set ρ : ℝ := s / (k + 1) with hρdef
    have hρ : 0 < ρ := by positivity
    have hρs : ρ ≤ s := div_le_self hs.le (by linarith)
    set g : E → F := fun w => iteratedFDeriv ℂ k f w (Fin.tail v) with hgdef
    have hdiffAt : ∀ w ∈ U, DifferentiableAt ℂ (iteratedFDeriv ℂ k f) w := fun w hw =>
      (hcd.contDiffAt (hU.mem_nhds hw)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    have hgdiff : DifferentiableOn ℂ g U := fun w hw =>
      ((hdiffAt w hw).continuousMultilinear_apply_const (Fin.tail v)).differentiableWithinAt
    have hgb : ∀ w ∈ closedBall y ρ,
        ‖g w‖ ≤ M * ((k + 1 : ℝ) / s) ^ k * ∏ i : Fin k, ‖Fin.tail v i‖ := by
      intro w hw
      rcases Nat.eq_zero_or_pos k with hkz | hkpos
      · subst hkz
        have hwy : w ∈ closedBall y s := closedBall_subset_closedBall hρs hw
        simpa [g, iteratedFDeriv_zero_apply] using hM w hwy
      have hkr : (0 : ℝ) < k := by exact_mod_cast hkpos
      have hsρeq : s - ρ = s * k / (k + 1) := by rw [hρdef]; field_simp; ring
      have hsρ : 0 < s - ρ := by rw [hsρeq]; positivity
      have hsub : closedBall w (s - ρ) ⊆ closedBall y s := by
        refine closedBall_subset_closedBall' ?_
        rw [mem_closedBall] at hw
        linarith
      have h1 := ih w (s - ρ) M hsρ (hsub.trans hb) (fun z hz => hM z (hsub hz)) (Fin.tail v)
      have hk : (k : ℝ) / (s - ρ) = (k + 1 : ℝ) / s := by
        rw [hsρeq]; field_simp
      rw [hk] at h1
      exact h1
    have key := norm_fderiv_apply_le_of_closedBall hU hgdiff hρ
      ((closedBall_subset_closedBall hρs).trans hb) hgb (v 0)
    have heq : iteratedFDeriv ℂ (k + 1) f y v = fderiv ℂ g y (v 0) := by
      rw [iteratedFDeriv_succ_apply_left, hgdef,
        fderiv_continuousMultilinear_apply_const_apply
          (hdiffAt y (hb (mem_closedBall_self hs.le))) (Fin.tail v) (v 0)]
    rw [heq]
    refine key.trans (le_of_eq ?_)
    rw [Fin.prod_univ_succ, hρdef, div_div_eq_mul_div]
    simp only [Fin.tail]
    push_cast
    ring

/-- The operator norm form of `norm_iteratedFDeriv_apply_le`. -/
theorem norm_iteratedFDeriv_le {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) {y : E} {s M : ℝ} (hs : 0 < s)
    (hb : closedBall y s ⊆ U) (hM : ∀ w ∈ closedBall y s, ‖f w‖ ≤ M) :
    ‖iteratedFDeriv ℂ k f y‖ ≤ M * ((k : ℝ) / s) ^ k := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self hs.le))
  exact ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    (norm_iteratedFDeriv_apply_le hU hf k y s M hs hb hM)

/-- `k^k ≤ e^k k!`. -/
theorem pow_self_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp 1 ^ k * k ! := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_le_iff₀ (by positivity)] at h
  calc (k : ℝ) ^ k ≤ Real.exp k * k ! := h
    _ = Real.exp 1 ^ k * k ! := by rw [← Real.exp_nat_mul, mul_one]

/-- **Factorial bounds for the iterated derivatives.** -/
theorem norm_iteratedFDeriv_le_factorial {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) {y : E} {s M : ℝ} (hs : 0 < s)
    (hb : closedBall y s ⊆ U) (hM : ∀ w ∈ closedBall y s, ‖f w‖ ≤ M) :
    ‖iteratedFDeriv ℂ k f y‖ ≤ M * (Real.exp 1 / s) ^ k * k ! := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_closedBall_self hs.le))
  refine (norm_iteratedFDeriv_le hU hf k hs hb hM).trans ?_
  have hsk : 0 < s ^ k := by positivity
  calc M * ((k : ℝ) / s) ^ k = M * (k : ℝ) ^ k / s ^ k := by rw [div_pow]; ring
    _ ≤ M * (Real.exp 1 ^ k * k !) / s ^ k := by
        gcongr
        exact pow_self_le_exp_mul_factorial k
    _ = M * (Real.exp 1 / s) ^ k * k ! := by rw [div_pow]; ring

/-- **Complex differentiable functions of several variables are analytic.** A function on an
open subset `U` of a finite-dimensional complex normed space that is complex differentiable on `U`
is complex analytic at every point of `U`. -/
theorem analyticAt_of_differentiableOn {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {x : E} (hx : x ∈ U) : AnalyticAt ℂ f x := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  set r : ℝ := ε / 4 with hrdef
  have hr : 0 < r := by positivity
  have h2r : closedBall x (2 * r) ⊆ U :=
    (closedBall_subset_ball (by rw [hrdef]; linarith)).trans hεU
  obtain ⟨M, hM⟩ := (isCompact_closedBall x (2 * r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono h2r)
  have hcd : ContDiffOn ℂ ∞ f U := contDiffOn_of_differentiableOn hU hf
  have hballU : ball x r ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans h2r)
  have hreal : ContDiffOn ℝ ∞ f (ball x r) := (hcd.restrict_scalars ℝ).mono hballU
  have hbound : ∀ y ∈ ball x r, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k f y‖ ≤ M * (Real.exp 1 / r) ^ k * k ! := by
    intro y hy k
    have hyU : y ∈ U := hballU hy
    have hsub : closedBall y r ⊆ closedBall x (2 * r) := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_ball] at hy
      linarith
    rw [← ((hcd.contDiffAt (hU.mem_nhds hyU)).of_le
      (by exact_mod_cast le_top : ((k : ℕ∞ω)) ≤ ∞)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    simp only [Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars]
    exact norm_iteratedFDeriv_le_factorial hU hf k hr (hsub.trans h2r)
      (fun w hw => hM w (hsub hw))
  have hps := hasFPowerSeriesOnBall_realTaylorSeries_of_iteratedFDeriv_le_factorial hr hreal hbound
  set p : FormalMultilinearSeries ℂ E F := fun n => ((n ! : ℂ)⁻¹) • iteratedFDeriv ℂ n f x
  have hterm : ∀ (n : ℕ) (y : E), p n (fun _ => y) = realTaylorSeries f x n (fun _ => y) := by
    intro n y
    have hxU : x ∈ U := hx
    rw [realTaylorSeries_apply, ← ((hcd.contDiffAt (hU.mem_nhds hxU)).of_le
      (by exact_mod_cast le_top : ((n : ℕ∞ω)) ≤ ∞)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    simp only [p, Function.comp_apply, smul_apply,
      ContinuousMultilinearMap.coe_restrictScalars]
    rw [← Complex.coe_smul]
    simp
  have hnorm : ∀ n : ℕ, ‖p n‖ ≤ ‖realTaylorSeries f x n‖ := by
    intro n
    have hxU : x ∈ U := hx
    rw [realTaylorSeries_apply, ← ((hcd.contDiffAt (hU.mem_nhds hxU)).of_le
      (by exact_mod_cast le_top : ((n : ℕ∞ω)) ≤ ∞)).restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    simp only [p, Function.comp_apply, norm_smul, ContinuousMultilinearMap.norm_restrictScalars]
    simp
  refine ⟨p, _, ⟨hps.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm), hps.r_pos,
    fun {y} hy => ?_⟩⟩
  have h := hps.hasSum hy
  simpa only [hterm] using h

/-- The `AnalyticOnNhd` form of `analyticAt_of_differentiableOn`. -/
theorem analyticOnNhd_of_differentiableOn {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U :=
  fun _ hx => analyticAt_of_differentiableOn hU hf hx

end Iterated

end Langlands.Analysis.SeveralComplex
