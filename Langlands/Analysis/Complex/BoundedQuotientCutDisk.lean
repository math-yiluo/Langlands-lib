import Langlands.Analysis.Complex.BoundedHolomorphicQuotient

/-! # A bounded quotient on part of the unit disk -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.ComplexAnalysis

open Complex Metric Set MeromorphicOn Filter InnerProductSpace
open scoped Topology

-- The following four auxiliary proofs follow BoundedHolomorphicQuotient.
private theorem order_ne_top_on_disk {g : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hg₀ : g 0 ≠ 0) :
    ∀ z ∈ closedBall 0 R, meromorphicOrderAt g z ≠ ⊤ := by
  have h0 := mem_closedBall_self (x := (0 : ℂ)) hR
  apply (hg.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
    (Metric.isConnected_closedBall hR)).1
  exact ⟨0, h0, ((hg 0 h0).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hg₀).trans_ne
    WithTop.zero_ne_top⟩

private theorem exists_radius_without_zeros {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (ball 0 1)) (hg₀ : g 0 ≠ 0) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d < 1) :
    ∃ R : ℝ, d < R ∧ R < 1 ∧ ∀ z ∈ sphere 0 R, g z ≠ 0 := by
  let B := (d + 1) / 2
  have hdB : d < B := by dsimp [B]; linarith
  have hB : B < 1 := by dsimp [B]; linarith
  have hBg : AnalyticOnNhd ℂ g (closedBall 0 B) := hg.mono (closedBall_subset_ball hB)
  let D := divisor g (closedBall 0 B)
  have hfin := (D.finiteSupport (isCompact_closedBall (0 : ℂ) B)).image (fun z : ℂ => ‖z‖)
  obtain ⟨R, hR, hRf⟩ := ((Set.Ioo_infinite hdB).sdiff hfin).nonempty
  refine ⟨R, hR.1, hR.2.trans hB, ?_⟩
  intro z hz hz0
  have hzB : z ∈ closedBall 0 B :=
    (closedBall_subset_closedBall hR.2.le) (sphere_subset_closedBall hz)
  have hd : z ∈ D.support := by
    intro h
    have hD : D z = 0 := by simpa only [Function.mem_support, not_not] using h
    rw [show D z = (meromorphicOrderAt g z).untop₀ from divisor_apply hBg.meromorphicOn hzB,
      WithTop.untop₀_eq_zero] at hD
    exact ((hBg z hzB).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
      (hD.resolve_right (order_ne_top_on_disk (hd₀.trans hdB.le) hBg hg₀ z hzB))) hz0
  exact hRf ⟨z, hd, mem_sphere_zero_iff_norm.mp hz⟩

private theorem norm_le_on_disk_of_boundary {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hb : ∀ z ∈ sphere 0 R, ‖g z‖ ≤ 1) : ∀ z ∈ closedBall 0 R, ‖g z‖ ≤ 1 := by
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 R) isBounded_ball
  · exact (hg.differentiableOn.mono (closure_ball_subset_closedBall)).diffContOnCl
  · simpa only [frontier_ball _ hR.ne'] using hb
  · rwa [closure_ball _ hR.ne']

private theorem decomp_log_norm_on_sphere {g j : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hb : ∀ z ∈ sphere 0 R, g z ≠ 0)
    (D : ECanonicalDecomp g j R) : (∀ z ∈ sphere 0 R, ‖j z‖ = ‖g z‖) ∧
      (g 0 ≠ 0 → Real.log ‖g 0‖ ≤ Real.log ‖j 0‖) := by
  have hDs : divisor g (sphere 0 R) = 0 := by
    ext z
    by_cases hz : z ∈ sphere 0 R
    · have hn := (hg z (sphere_subset_closedBall hz)).meromorphicNFAt
      rw [divisor_apply (hg.meromorphicOn.mono_set sphere_subset_closedBall) hz,
        hn.meromorphicOrderAt_eq_zero_iff.mpr (hb z hz), WithTop.untop₀_zero]
      rfl
    · exact (divisor g (sphere 0 R)).apply_eq_zero_of_notMem hz
  constructor
  · intro z hz
    have hz' : z ∈ closedBall 0 R := sphere_subset_closedBall hz
    have ho := (hg z hz').meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hb z hz)
    apply (Real.log_injOn_pos (norm_pos_iff.mpr (D.ne_zero z hz')) (norm_pos_iff.mpr (hb z hz)))
    rw [D.log_norm_eq hz' ho hR, hDs,
      (hg z hz').meromorphicTrailingCoeffAt_of_ne_zero (hb z hz)]
    have hsum : ∑ᶠ x, (divisor g (ball 0 R) x : ℝ) * Real.log ‖canonicalFactor R x z‖ = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
      by_cases hx : x ∈ ball 0 R
      · rw [norm_canonicalFactor_eval_circle_eq_one hx hz, Real.log_one, mul_zero]
      · simp [hx]
    simp only [hsum, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, Int.cast_zero,
      zero_mul, finsum_zero, sub_self, zero_add]
  · intro hg₀
    have h0 := mem_closedBall_self (x := (0 : ℂ)) hR.le
    have h₀ := hg 0 h0
    have ho := h₀.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hg₀
    rw [D.log_norm_eq h0 ho hR, hDs, h₀.meromorphicTrailingCoeffAt_of_ne_zero hg₀]
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, Int.cast_zero, zero_mul,
      finsum_zero, sub_zero, le_add_iff_nonneg_left]
    apply finsum_nonneg
    intro x
    by_cases hx : x ∈ ball 0 R
    · by_cases hx0 : x = 0
      · subst x
        rw [divisor_apply (hg.meromorphicOn.mono_set ball_subset_closedBall) hx,
          ho, WithTop.untop₀_zero, Int.cast_zero, zero_mul]
      · have hnorm : 1 ≤ ‖canonicalFactor R x 0‖ := by
          rw [canonicalFactor_apply]
          simp only [mul_zero, sub_zero, zero_sub, norm_div, norm_pow, norm_neg,
            Complex.norm_of_nonneg hR.le, norm_mul]
          apply (le_div_iff₀ (mul_pos hR (norm_pos_iff.mpr hx0))).2
          rw [one_mul, pow_two]
          exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le hR.le
        exact mul_nonneg (by exact_mod_cast (hg.mono ball_subset_closedBall).divisor_nonneg x)
          (Real.log_nonneg hnorm)
    · simp [hx]

/-- The subdomain of a disk where a continuous real function is nonnegative.
The closed radial edge is included. -/
def cutDisk (p : ℂ → ℝ) (R : ℝ) := closedBall (0 : ℂ) R ∩ p ⁻¹' Ici 0

private theorem cutDisk_bound {p : ℂ → ℝ} (hp : ContinuousOn p (ball 0 1))
    {R : ℝ} (hR : R < 1) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (cutDisk p R))
    (hc : ∀ z ∈ sphere (0 : ℂ) R, 0 ≤ p z → ‖f z‖ ≤ 1)
    (he : ∀ z ∈ closedBall (0 : ℂ) R, p z = 0 → ‖f z‖ ≤ 1) :
    ∀ z ∈ cutDisk p R, ‖f z‖ ≤ 1 := by
  have hclosed : IsClosed (cutDisk p R) :=
    (hp.mono (closedBall_subset_ball hR)).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := cutDisk p R) (isBounded_closedBall.subset inter_subset_left)
    (hclosed.diffContOnCl_iff.mpr hf.differentiableOn) ?_ (subset_closure hz)
  intro x hx
  obtain ⟨hb, hp₀⟩ := hclosed.frontier_subset hx
  by_cases h : x ∈ sphere (0 : ℂ) R
  · exact hc x h hp₀
  apply he x hb
  apply le_antisymm _ hp₀
  by_contra! hpos
  have hi : x ∈ ball (0 : ℂ) R := by
    exact lt_of_le_of_ne (mem_closedBall.mp hb) (fun h' => h (mem_sphere.mpr h'))
  have hpx := hp.continuousAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR hb))
  exact hx.2 (mem_interior_iff_mem_nhds.mpr (inter_mem (closedBall_mem_nhds_of_mem hi)
    (hpx (Ici_mem_nhds hpos))))

private theorem inv_bound_of_nonvanishing {J : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hR₁ : R < 1)
    (hJ : AnalyticOnNhd ℂ J (closedBall 0 R)) (hn : ∀ z ∈ closedBall 0 R, J z ≠ 0)
    (hb : ∀ z ∈ closedBall 0 R, ‖J z‖ ≤ 1) {w : ℂ} (hw : (1 + ‖w‖) / 2 < R)
    {L : ℝ} (hL : L ≤ Real.log ‖J 0‖) :
    ‖J w‖⁻¹ ≤ Real.exp (10 * (1 - L) / (1 - ‖w‖)) := by
  let j (z : ℂ) := J (R * z)
  have hr (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (R : ℂ) * z ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le (mem_ball_zero_iff.mp hz).le
  have hj : AnalyticOnNhd ℂ j (ball 0 1) := fun z hz =>
    (hJ _ (hr z hz)).comp (analyticAt_const.mul analyticAt_id)
  have hn' (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : j z ≠ 0 := hn _ (hr z hz)
  have hb' (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖j z‖ ≤ 1 := hb _ (hr z hz)
  have hw' : ‖w‖ < 1 := by linarith
  have hwR : w / (R : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_of_nonneg hR.le, div_lt_iff₀ hR]
    linarith
  have h := boundedHolomorphicQuotientDiskGrowth j (fun z => (j z)⁻¹) hj (hj.inv hn')
    (hn' _ (mem_ball_self zero_lt_one)) hb' (fun z hz => by rw [mul_inv_cancel₀ (hn' z hz), norm_one])
    _ hwR
  have hne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [j, mul_div_cancel₀ _ hne, mul_zero, norm_inv, norm_div,
    Complex.norm_of_nonneg hR.le] at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_nonpos (norm_nonneg _) (hb _ (mem_closedBall_self hR.le))
  have hd : (1 - ‖w‖) / 2 ≤ 1 - ‖w‖ / R := by
    have hsub : R - ‖w‖ ≤ (R - ‖w‖) / R := by
      rw [le_div_iff₀ hR]
      exact mul_le_of_le_one_right (by linarith) hR₁.le
    rw [sub_div, div_self hR.ne'] at hsub
    linarith
  rw [div_le_div_iff₀ (by linarith : 0 < 1 - ‖w‖ / R) (by linarith : 0 < 1 - ‖w‖)]
  nlinarith [mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hw'.le),
    mul_le_mul_of_nonneg_left hd (show 0 ≤ 1 - L by linarith)]

/-- Suppose a denominator `G` is bounded by one on the unit disk and is nonzero at
its centre. On the part `p ≥ 0`, let the analytic quotient `H` satisfy `‖G H‖ ≤ 1`.
A unit bound for `H` on the cut `p = 0` suffices for the disk growth estimate. -/
theorem boundedHolomorphicQuotient_cutDisk {p : ℂ → ℝ} (hp : ContinuousOn p (ball 0 1))
    {G H : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G (ball 0 1)) (hG₀ : G 0 ≠ 0)
    (hGbd : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1)
    (hH : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ p z → AnalyticAt ℂ H z)
    (hprod : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ p z → ‖G z * H z‖ ≤ 1)
    (hcut : ∀ z ∈ ball (0 : ℂ) 1, p z = 0 → ‖H z‖ ≤ 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hpw : 0 ≤ p w) :
    ‖H w‖ ≤ Real.exp (10 * (1 - Real.log ‖G 0‖) / (1 - ‖w‖)) := by
  have hwl : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  obtain ⟨R, hwR, hR1, hRnonzero⟩ := exists_radius_without_zeros hG hG₀
    (d := (1 + ‖w‖) / 2) (by positivity) (by linarith)
  have hR : 0 < R := by linarith [norm_nonneg w]
  have hwR' : w ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (by linarith)
  have hGc := hG.mono (closedBall_subset_ball hR1)
  obtain ⟨J, D⟩ := hGc.meromorphicOn.exists_ecanonicalDecomp
    (fun z => order_ne_top_on_disk hR.le hGc hG₀ z z.property)
  obtain ⟨hJnorm, hJ0⟩ := decomp_log_norm_on_sphere hR hGc hRnonzero D
  have hJbd := norm_le_on_disk_of_boundary hR D.analyticOnNhd fun z hz =>
    (hJnorm z hz).le.trans (hGbd z (sphere_subset_ball hR1 hz))
  have hm : ‖J w * H w‖ ≤ 1 := by
    refine cutDisk_bound hp hR1 (f := fun z => J z * H z) ?_ ?_ ?_ w ⟨hwR', hpw⟩
    · exact fun z hz => (D.analyticOnNhd z hz.1).mul (hH z (closedBall_subset_ball hR1 hz.1) hz.2)
    · intro z hz hpz
      rw [norm_mul, hJnorm z hz, ← norm_mul]
      exact hprod z (sphere_subset_ball hR1 hz) hpz
    · intro z hz hpz
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hJbd z hz)).trans
        (hcut z (closedBall_subset_ball hR1 hz) hpz)
  refine le_trans ?_ (inv_bound_of_nonvanishing hR hR1 D.analyticOnNhd D.ne_zero hJbd hwR (hJ0 hG₀))
  rw [← one_div, le_div_iff₀ (norm_pos_iff.mpr (D.ne_zero w hwR')), mul_comm, ← norm_mul]
  exact hm

end Langlands.ComplexAnalysis
