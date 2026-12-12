import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Uniform convergence of all word derivatives on an open set -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Filter Module
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : Set E}

private theorem uniformLimitOfEvaluations {D : ℕ → E → E →L[ℝ] F} {g : E → E → F}
    (h : ∀ Y, TendstoUniformlyOn (fun j x => D j x Y) (g Y) atTop s) :
    ∃ L : E → E →L[ℝ] F, TendstoUniformlyOn D L atTop s ∧
      ∀ x ∈ s, ∀ Y, L x Y = g Y x := by
  let e : E ≃L[ℝ] Fin (finrank ℝ E) → ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let T := (e.arrowCongr (1 : F ≃L[ℝ] F)).trans (ContinuousLinearEquiv.piRing _)
  let v (i : Fin (finrank ℝ E)) := e.symm (Pi.single i 1)
  let u (x : E) (i : Fin (finrank ℝ E)) := g (v i) x
  have hu : TendstoUniformlyOn (fun j x => T (D j x)) u atTop s := by
    rw [tendstoUniformlyOn_iff_tendstoUniformlyOnFilter, tendstoUniformlyOnFilter_iff_tendsto,
      uniformity_eq_comap_neg_add_nhds_zero, tendsto_comap_iff, tendsto_pi_nhds]
    intro i
    have hi := h (v i)
    rw [tendstoUniformlyOn_iff_tendstoUniformlyOnFilter, tendstoUniformlyOnFilter_iff_tendsto,
      uniformity_eq_comap_neg_add_nhds_zero, tendsto_comap_iff] at hi
    exact hi
  have hL : TendstoUniformlyOn D (T.symm ∘ u) atTop s := by
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      T.symm.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformlyOn hu
  refine ⟨_, hL, fun x hx Y => ?_⟩
  exact tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ F Y).continuous.tendsto _).comp
    (hL.tendsto_at hx)) ((h Y).tendsto_at hx)

/-- Suppose the functions indexed by words are differentiable, and prefixing `Y` to
any word evaluates its derivative on `Y`. Uniform convergence for each word preserves
these identities and gives smooth limits. -/
theorem smooth_word_limits_of_uniform (hs : IsOpen s)
    {f : ℕ → List E → E → F} {g : List E → E → F}
    (hd : ∀ j w x, x ∈ s → DifferentiableAt ℝ (f j w) x)
    (he : ∀ j w x, x ∈ s → ∀ Y, fderiv ℝ (f j w) x Y = f j (Y :: w) x)
    (hu : ∀ w, TendstoUniformlyOn (fun j => f j w) (g w) atTop s) :
    (∀ w, ContDiffOn ℝ ∞ (g w) s) ∧
    ∀ w x, x ∈ s → ∀ Y, fderiv ℝ (g w) x Y = g (Y :: w) x := by
  have hlim (w : List E) : ∀ x ∈ s, DifferentiableAt ℝ (g w) x ∧
      ∀ Y, fderiv ℝ (g w) x Y = g (Y :: w) x := by
    obtain ⟨L, hL, hEval⟩ := uniformLimitOfEvaluations
      (D := fun j => fderiv ℝ (f j w)) (g := fun Y => g (Y :: w)) (s := s)
      (fun Y => (hu (Y :: w)).congr (Eventually.of_forall fun j x hx => (he j w x hx Y).symm))
    intro x hx
    have h := hasFDerivAt_of_tendstoUniformlyOn hs hL
      (fun j y hy => (hd j w y hy).hasFDerivAt) (fun y hy => (hu w).tendsto_at hy) hx
    exact ⟨h.differentiableAt, by rw [h.fderiv]; exact hEval x hx⟩
  refine ⟨fun w => contDiffOn_infty.mpr fun k => ?_, fun w x hx => (hlim w x hx).2⟩
  induction k generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hlim w x hx).1.continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply hs.uniqueDiffOn]
    refine ⟨fun x hx => (hlim w x hx).1.differentiableWithinAt, by simp, fun Y => ?_⟩
    apply (ih (Y :: w)).congr
    intro x hx
    rw [fderivWithin_of_isOpen hs hx]
    exact (hlim w x hx).2 Y

end Langlands.RealReductive
