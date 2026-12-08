import Langlands.Analysis.HalfLineExponentialDecay

/-! # Two-sided vanishing for a finite-dimensional linear equation -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

private theorem eq_zero_of_hasDerivAt_mul {f : ℝ → ℂ} {lam : ℂ}
    (hd : ∀ t, HasDerivAt f (lam * f t) t)
    (hTop : Tendsto f atTop (𝓝 0)) (hBot : Tendsto f atBot (𝓝 0)) : f = 0 := by
  have hsol (t s : ℝ) : f t = Complex.exp (lam * ((t - s : ℝ) : ℂ)) * f s := by
    let e (v : ℝ) := Complex.exp (lam * ((t - v : ℝ) : ℂ))
    have he (v : ℝ) : HasDerivAt e (-lam * e v) v := by
      have h : HasDerivAt (fun x : ℝ => ((t - x : ℝ) : ℂ)) (-1) v := by
        simpa using ((hasDerivAt_const v t).sub (hasDerivAt_id v)).ofReal_comp
      convert (h.const_mul lam).cexp using 1
      simp [e, mul_comm]
    have hprod (v : ℝ) : HasDerivAt (fun x => e x * f x) 0 v := by
      convert (he v).mul (hd v) using 1
      ring
    have hconst := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := s) (b := t) (fun v _ => hprod v) intervalIntegrable_const
    simpa [e, sub_eq_zero, eq_comm] using hconst
  ext t
  have h₀ : ‖f t‖ = 0 := by
    rcases le_total 0 lam.re with hlam | hlam
    · have hbound : ∀ᶠ s in atTop, ‖f t‖ ≤ ‖f s‖ := (eventually_ge_atTop t).mono fun s hs => by
        have he : 1 ≤ ‖Complex.exp (lam * ((s - t : ℝ) : ℂ))‖ := by
          rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_nonneg hlam (sub_nonneg.mpr hs)
        rw [hsol s t, norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) he
      apply le_antisymm _ (norm_nonneg _)
      exact ge_of_tendsto (by simpa using hTop.norm) hbound
    · have hbound : ∀ᶠ s in atBot, ‖f t‖ ≤ ‖f s‖ := (eventually_le_atBot t).mono fun s hs => by
        have he : 1 ≤ ‖Complex.exp (lam * ((s - t : ℝ) : ℂ))‖ := by
          rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_nonneg_of_nonpos_of_nonpos hlam (sub_nonpos.mpr hs)
        rw [hsol s t, norm_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) he
      apply le_antisymm _ (norm_nonneg _)
      exact ge_of_tendsto (by simpa using hBot.norm) hbound
  exact norm_eq_zero.mp h₀

variable {V Q : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]

/-- A solution family that factors through a finite-dimensional quotient
and tends to zero at both ends of the line vanishes identically. -/
theorem eq_zero_of_twoSidedLimits_of_finiteDimensional_quotient [FiniteDimensional ℂ Q]
    (w : V →ₗ[ℂ] ℝ → ℂ) (A : Module.End ℂ V) (q : V →ₗ[ℂ] Q) (T : Module.End ℂ Q)
    (hq : Function.Surjective q) (hAT : ∀ x, q (A x) = T (q x))
    (hker : ∀ x, q x = 0 → w x = 0)
    (hd : ∀ x t, HasDerivAt (w x) (w (A x) t) t)
    (hlim : ∀ x, Tendsto (w x) atTop (𝓝 0) ∧ Tendsto (w x) atBot (𝓝 0))
    (x : V) : w x = 0 := by
  let S := w.ker
  have hgen (lam : ℂ) (n : ℕ) (u : V) (hu : ((T - lam • 1) ^ n) (q u) = 0) : u ∈ S := by
    induction n generalizing u with
    | zero =>
      apply hker u
      simpa only [pow_zero, Module.End.one_apply] using hu
    | succ n ih =>
      let v := (A - lam • 1) u
      have hqv : q v = (T - lam • 1) (q u) := by
        simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          map_sub, map_smul, hAT]
      have hv : w v = 0 := by
        apply ih
        rw [hqv, ← Module.End.mul_apply, ← pow_succ]
        exact hu
      have hD (t : ℝ) : HasDerivAt (w u) (lam * w u t) t := by
        have hAu : A u = v + lam • u := by
          simp only [v, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_add_cancel]
        simpa [hAu, hv, smul_eq_mul] using hd u t
      exact eq_zero_of_hasDerivAt_mul hD (hlim u).1 (hlim u).2
  have hle : (⨆ lam : ℂ, T.maxGenEigenspace lam) ≤ S.map q := by
    refine iSup_le fun lam y hy => ?_
    obtain ⟨u, rfl⟩ := hq y
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace T lam (q u)).mp hy
    exact ⟨u, hgen lam n u hn, rfl⟩
  rw [Module.End.iSup_maxGenEigenspace_eq_top] at hle
  obtain ⟨u, hu, he⟩ := hle (Submodule.mem_top : q x ∈ (⊤ : Submodule ℂ Q))
  have hdiff : x - u ∈ S := hker (x - u) (by rw [map_sub, he, sub_self])
  have hx : x ∈ S := by simpa only [sub_add_cancel] using S.add_mem hdiff hu
  exact hx

end Langlands.Analysis
