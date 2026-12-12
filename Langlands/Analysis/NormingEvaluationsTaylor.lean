import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiation detected by norming linear evaluations -/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Langlands.Analysis

/-- A common quadratic Taylor estimate for a norming family of evaluations gives the
Fréchet derivative in the original norm. -/
theorem hasFDerivAt_of_norming_evaluations
    {I V W F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (eval : I → W →L[ℝ] F) {K : ℝ}
    (hnorm : ∀ w : W, ∀ B : ℝ, 0 ≤ B → (∀ i, ‖eval i w‖ ≤ B) → ‖w‖ ≤ K * B)
    {f : V → W} {D : V → V →L[ℝ] W} {a : V}
    (hD : ∀ i x, HasFDerivAt (fun y => eval i (f y)) ((eval i).comp (D x)) x)
    (hlocal : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 a, ∀ i v,
      ∃ L : V →L[ℝ] F, HasFDerivAt (fun y => eval i (D y v)) L x ∧ ‖L v‖ ≤ C * ‖v‖ ^ 2) :
    HasFDerivAt f (D a) a := by
  obtain ⟨C, hC, hlocal⟩ := hlocal
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hlocal
  have hTaylor (x : V) (hx : x ∈ Metric.ball a r) (i : I) :
      ‖eval i (f x - f a - D a (x - a))‖ ≤ C * ‖x - a‖ ^ 2 := by
    let v := x - a
    let line (t : ℝ) := a + t • v
    let g (t : ℝ) := eval i (f (line t))
    let g' (t : ℝ) := eval i (D (line t) v)
    have hline (t : ℝ) : HasDerivAt line v t := by
      simpa only [line, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add a
    have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : line t ∈ Metric.ball a r := by
      rw [Metric.mem_ball, dist_eq_norm, show line t - a = t • v by simp [line], norm_smul,
        Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (by
        simpa only [Metric.mem_ball, dist_eq_norm, v] using hx)
    have hfirst (t : ℝ) : HasDerivAt g (g' t) t :=
      (hD i (line t)).comp_hasDerivAt t (hline t)
    have hsecond (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt g' (deriv g' t) t ∧ ‖deriv g' t‖ ≤ C * ‖v‖ ^ 2 := by
      obtain ⟨L, hL, hbound⟩ := hball (line t) (hin t ht) i v
      have hd : HasDerivAt g' (L v) t := hL.comp_hasDerivAt t (hline t)
      rw [hd.deriv]
      exact ⟨hd, hbound⟩
    have hdiff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖g' t - g' 0‖ ≤ C * ‖v‖ ^ 2 := by
      have h := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun s hs => (hsecond s hs).1.hasDerivWithinAt)
        (fun s hs => (hsecond s (Ico_subset_Icc_self hs)).2) t ht
      rw [sub_zero] at h
      exact h.trans (mul_le_of_le_one_right (mul_nonneg hC (sq_nonneg _)) ht.2)
    let rem (t : ℝ) := g t - t • g' 0
    have hrem (t : ℝ) : HasDerivAt rem (g' t - g' 0) t := by
      change HasDerivAt (g - fun s : ℝ => s • g' 0) (g' t - g' 0) t
      simpa only [id_eq, one_smul] using (hfirst t).sub ((hasDerivAt_id t).smul_const (g' 0))
    have hbound := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hrem t).hasDerivWithinAt) (fun t ht => hdiff t (Ico_subset_Icc_self ht))
    have hline_one : line 1 = x := by simp only [line, one_smul, v, ← add_sub_assoc, add_sub_cancel_left]
    have hline_zero : line 0 = a := by simp [line]
    rw [map_sub, map_sub, sub_right_comm]
    simpa only [rem, g, g', hline_one, hline_zero, zero_smul, sub_zero, one_smul, map_sub, v] using hbound
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr fun ε hε => ?_)
  have hcont : ContinuousAt (fun x : V => (K * C) * ‖x - a‖) a :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt
  have hsmall : ∀ᶠ x : V in 𝓝 a, (K * C) * ‖x - a‖ < ε := by
    simpa only [id_eq, sub_self, norm_zero, mul_zero] using
      hcont.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds
        (show (K * C) * ‖a - a‖ < ε by simpa using hε))
  filter_upwards [Metric.ball_mem_nhds a hr, hsmall] with x hx hs
  calc
    ‖f x - f a - D a (x - a)‖ ≤ K * (C * ‖x - a‖ ^ 2) :=
      hnorm _ _ (mul_nonneg hC (sq_nonneg _)) (hTaylor x hx)
    _ = ((K * C) * ‖x - a‖) * ‖x - a‖ := by ring
    _ ≤ ε * ‖x - a‖ := mul_le_mul_of_nonneg_right hs.le (norm_nonneg _)

end Langlands.Analysis
