import Langlands.Stabilization.Ordinary.Spectral.OrbitGrowth

/-! # Smooth tests translated along Weyl orbits -/

noncomputable section
set_option autoImplicit false

open MeasureTheory
open scoped Classical ContDiff Topology

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group W] [Fintype W] (ρ : W →* V ≃ₗᵢ[ℝ] V)

/-- Translate the same smooth test by each point in the orbit of `n • v`,
counting stabilizer multiplicity. -/
def orbitShift (f : V → ℂ) (v : V) (n : ℕ) (x : V) : ℂ :=
  ∑ w : W, f (x - n • ρ w v)

variable {ρ} {N : ℝ} {f : V → ℂ}

theorem BoundedTest.orbitShift (hf : BoundedTest ρ N f) (v : V) (n : ℕ) :
    BoundedTest ρ (N + n * ‖v‖) (Multiplier.orbitShift ρ f v n) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ContDiff.sum (s := Finset.univ)
      (f := fun w x => f (x - n • ρ w v))
      (fun w _ => hf.smooth.comp (contDiff_id.sub contDiff_const))
  · intro x hx
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hn : ‖n • ρ w v‖ ≤ n * ‖v‖ := by
      simpa only [LinearIsometryEquiv.norm_map] using
        (show ‖n • ρ w v‖ ≤ n * ‖ρ w v‖ from norm_nsmul_le)
    exact (norm_le_norm_sub_add x (n • ρ w v)).trans (add_le_add (hf.bound _ hw) hn)
  · intro a x
    unfold Multiplier.orbitShift
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun w => ?_)
    rw [← hf.invariant a, map_sub, map_nsmul]
    change f (ρ a x - n • ρ a (ρ w v)) = f (ρ a x - n • ρ (a * w) v)
    simp only [map_mul]
    rfl

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem BoundedTest.laplace_orbitShift (hf : BoundedTest ρ N f) (v : V) (n : ℕ)
    (z : V →L[ℝ] ℂ) :
    laplace (Multiplier.orbitShift ρ f v n) z =
      laplace f z * ∑ w, Complex.exp (z (ρ w v)) ^ n := by
  have hi (w : W) (_ : w ∈ Finset.univ) :
      Integrable (fun x => Complex.exp (z x) * f (x - n • ρ w v)) := by
    apply laplace_integrable (hf.smooth.continuous.comp (continuous_id.sub continuous_const))
    simp only [sub_eq_add_neg]
    exact hf.compact.comp_homeomorph (Homeomorph.addRight (-(n • ρ w v)))
  unfold laplace Multiplier.orbitShift
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun w _ => ?_
  simpa only [laplace, map_nsmul, nsmul_eq_mul, Complex.exp_nat_mul] using
    laplace_translate f z (n • ρ w v)

/-- In every positive support radius there is a nonnegative invariant
smoothing test whose transform does not vanish at the specified functional. -/
theorem exists_smoothing (ρ : W →* V ≃ₗᵢ[ℝ] V) (z : V →L[ℝ] ℂ) (hN : 0 < N) :
    ∃ f : V → ℂ, BoundedTest ρ N f ∧ (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) ∧
      0 < (laplace f z).re := by
  have hpos : {x | 0 < (Complex.exp (z x)).re} ∈ 𝓝 (0 : V) :=
    (Complex.continuous_re.comp z.continuous.cexp).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by simp))
  obtain ⟨d, hd, hd'⟩ := Metric.mem_nhds_iff.mp hpos
  let r := min d N
  have hr : 0 < r := lt_min hd hN
  let b : ContDiffBump (0 : V) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let u (x : V) := ∑ w, b (ρ w x)
  have hu : ContDiff ℝ ∞ u := by
    exact ContDiff.sum (s := Finset.univ) (f := fun w x => b (ρ w x))
      (fun w _ => b.contDiff.comp (ρ w).toContinuousLinearEquiv.contDiff)
  have hu₀ (x : V) : 0 ≤ u x := Finset.sum_nonneg fun _ _ => b.nonneg
  have hub (x : V) (hx : u x ≠ 0) : ‖x‖ < r := by
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact lt_of_not_ge fun he => hw (b.zero_of_le_dist (by simpa using he))
  let f (x : V) : ℂ := u x
  have hf : BoundedTest ρ N f := by
    refine ⟨Complex.ofRealCLM.contDiff.comp hu, fun x hx => ?_, fun a x => ?_⟩
    · exact (hub x (by simpa [f] using hx)).le.trans (min_le_right _ _)
    · apply congrArg Complex.ofReal
      refine Fintype.sum_equiv (Equiv.mulRight a) _ _ (fun w => ?_)
      change b (ρ w (ρ a x)) = b (ρ (w * a) x)
      simp only [map_mul]
      rfl
  refine ⟨f, hf, fun x => by simp [f, hu₀], ?_⟩
  have he := Complex.reCLM.integral_comp_comm (laplace_integrable hf.smooth.continuous hf.compact z)
  change 0 < Complex.reCLM (∫ x, Complex.exp (z x) * f x)
  rw [← he]
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
  · exact Complex.continuous_re.comp (z.continuous.cexp.mul hf.smooth.continuous)
  · exact (hf.compact.mul_left (f := fun x => Complex.exp (z x))).comp_left (by simp)
  · intro x
    change 0 ≤ (Complex.exp (z x) * (u x : ℂ)).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hx : u x = 0
    · simp [hx]
    have h : 0 < (Complex.exp (z x)).re := hd' (by
      rw [Metric.mem_ball, dist_zero_right]
      exact (hub x hx).trans_le (min_le_left _ _))
    exact mul_nonneg h.le (hu₀ x)
  · have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    change (Complex.exp (z 0) * f 0).re ≠ 0
    simp [f, u, hb, Fintype.card_ne_zero]

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
