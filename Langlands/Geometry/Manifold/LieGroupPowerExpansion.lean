import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Expansion of the fourth power near the identity of a Lie group -/

open Asymptotics Filter Set
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]

local notation "e" => extChartAt I (1 : G)

/-- The portion of the identity chart whose coordinate is at distance less than
`r` from the coordinate of the identity. -/
def identityChartBall (r : ℝ) : Set G := (e).source ∩ e ⁻¹' Metric.ball (e 1) r

theorem isOpen_identityChartBall (r : ℝ) : IsOpen (identityChartBall (G := G) I r) :=
  (continuousOn_extChartAt (I := I) (1 : G)).isOpen_inter_preimage
    (isOpen_extChartAt_source (I := I) (1 : G)) Metric.isOpen_ball

theorem one_mem_identityChartBall {r : ℝ} (hr : 0 < r) :
    (1 : G) ∈ identityChartBall I r :=
  ⟨mem_extChartAt_source _, Metric.mem_ball_self hr⟩

variable [LieGroup I ∞ G]

private theorem hasMFDerivAt_power_at_one (n : ℕ) :
    HasMFDerivAt I I (fun g : G ↦ g ^ n) 1 (n • ContinuousLinearMap.id ℝ E) := by
  have hm := (contMDiff_mul (G := G) I ∞).contMDiffAt (x := ((1 : G), (1 : G)))
  have hmd := hm.mdifferentiableAt (by simp)
  have hd : HasMFDerivAt (I.prod I) I (fun p : G × G ↦ p.1 * p.2)
      ((1 : G), (1 : G)) (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) := by
    refine hmd.hasMFDerivAt.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    rw [mfderiv_prod_eq_add_apply hmd]
    change (mfderiv I I (fun z : G ↦ z * 1) 1) p.1 +
      (mfderiv I I (fun z : G ↦ 1 * z) 1) p.2 = p.1 + p.2
    rw [show (fun z : G ↦ z * 1) = id from funext mul_one,
      show (fun z : G ↦ 1 * z) = id from funext one_mul, mfderiv_id]
    rfl
  induction n with
  | zero =>
    rw [show (fun g : G ↦ g ^ 0) = fun _ ↦ 1 from funext pow_zero, zero_nsmul]
    exact hasMFDerivAt_const (I := I) (I' := I) (1 : G) (1 : G)
  | succ n ih =>
    have he : (((1 : G) ^ n), (1 : G)) = ((1 : G), (1 : G)) := by simp
    have h := (he ▸ hd).comp (f := fun g : G ↦ (g ^ n, g)) (1 : G)
      (ih.prodMk (hasMFDerivAt_id (I := I) (1 : G)))
    have h' : HasMFDerivAt I I (fun g : G ↦ g ^ n * g) 1
        ((n + 1) • ContinuousLinearMap.id ℝ E) :=
      h.congr_mfderiv (ContinuousLinearMap.ext fun x ↦ by
        change (n • ContinuousLinearMap.id ℝ E) x + ContinuousLinearMap.id ℝ E x =
          ((n + 1) • ContinuousLinearMap.id ℝ E) x
        rw [add_nsmul, one_nsmul, add_apply])
    rw [show (fun g : G ↦ g ^ (n + 1)) = (fun g ↦ g ^ n * g) from funext fun _ ↦ pow_succ _ _]
    exact h'

variable [I.Boundaryless]

/-- In a sufficiently small identity chart ball, taking the fourth power
increases distance in chart coordinates by at least a factor of two. -/
theorem exists_identityChartBall_fourthPower_expands :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ identityChartBall (G := G) I r,
      2 * ‖e g - e 1‖ ≤ ‖e (g ^ 4) - e 1‖ := by
  let Q : E → E := fun x ↦ e ((e).symm x ^ 4)
  have hq : Q (e 1) = e 1 := by
    change e ((e).symm (e 1) ^ 4) = e 1
    rw [(e).left_inv (mem_extChartAt_source _), one_pow]
  have hd := (hasMFDerivAt_power_at_one (G := G) I 4).2
  have hd' : HasFDerivAt Q (4 • ContinuousLinearMap.id ℝ E) (e 1) := by
    change HasFDerivWithinAt (writtenInExtChartAt I I (1 : G) (fun g : G ↦ g ^ 4))
      (4 • ContinuousLinearMap.id ℝ E) (range I) (e 1) at hd
    have hQ : writtenInExtChartAt I I (1 : G) (fun g : G ↦ g ^ 4) = Q := by
      funext x
      simp only [writtenInExtChartAt, one_pow, Function.comp_apply, Q]
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ, hQ] at hd
  have hsmall := (Asymptotics.isLittleO_iff.mp hd'.isLittleO) (show (0 : ℝ) < 2 by norm_num)
  have hlower : ∀ᶠ x in 𝓝 (e 1), 2 * ‖x - e 1‖ ≤ ‖Q x - e 1‖ := by
    filter_upwards [hsmall] with x hx
    change ‖Q x - Q (e 1) - (4 • ContinuousLinearMap.id ℝ E) (x - e 1)‖ ≤
      2 * ‖x - e 1‖ at hx
    rw [hq] at hx
    have ht : ‖(4 • ContinuousLinearMap.id ℝ E) (x - e 1)‖ ≤
        ‖Q x - e 1‖ + ‖Q x - e 1 - (4 • ContinuousLinearMap.id ℝ E) (x - e 1)‖ :=
      norm_le_insert _ _
    have hn : ‖(4 • ContinuousLinearMap.id ℝ E) (x - e 1)‖ = 4 * ‖x - e 1‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ]
      norm_num [smul_apply, norm_smul]
    rw [hn] at ht
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hlower
  refine ⟨r, hr, fun g hg ↦ ?_⟩
  have h := hball hg.2
  change 2 * ‖e g - e 1‖ ≤ ‖Q (e g) - e 1‖ at h
  simpa only [Q, (e).left_inv hg.1] using h

/-- Iterating the fourth-power map eventually leaves a small identity chart ball
unless the point is the identity. The last iterate inside the ball gives a
bound on the number of iterations in terms of the initial chart distance. -/
theorem exists_identityChartBall_fourthPower_exit :
    ∃ r : ℝ, 0 < r ∧ ∀ g ∈ identityChartBall (G := G) I r, g ≠ 1 →
      ∃ n : ℕ, g ^ (4 ^ (n + 1)) ∉ identityChartBall I r ∧
        (2 : ℝ) ^ n * ‖e g - e 1‖ ≤ r := by
  obtain ⟨r, hr, hstep⟩ := exists_identityChartBall_fourthPower_expands (G := G) I
  refine ⟨r, hr, fun g hg hne ↦ ?_⟩
  let U := identityChartBall (G := G) I r
  let p (n : ℕ) := g ^ (4 ^ n)
  have hp (n : ℕ) : p (n + 1) = p n ^ 4 := by simp only [p, pow_succ (4 : ℕ), pow_mul]
  have hz : 0 < ‖e g - e 1‖ := by
    apply norm_pos_iff.mpr
    intro h
    exact hne ((e).injOn hg.1 (mem_extChartAt_source _) (sub_eq_zero.mp h))
  have hgrow (n : ℕ) (h : ∀ j < n, p j ∈ U) :
      (2 : ℝ) ^ n * ‖e g - e 1‖ ≤ ‖e (p n) - e 1‖ := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [hp]
      calc
        (2 : ℝ) ^ (n + 1) * ‖e g - e 1‖ = 2 * (2 ^ n * ‖e g - e 1‖) := by rw [pow_succ]; ring
        _ ≤ 2 * ‖e (p n) - e 1‖ := mul_le_mul_of_nonneg_left
          (ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)) (by norm_num)
        _ ≤ ‖e (p n ^ 4) - e 1‖ := hstep _ (h n (Nat.lt_succ_self n))
  have hsize (n : ℕ) (hn : p n ∈ U) : ‖e (p n) - e 1‖ < r := by
    have h : dist (e (p n)) (e 1) < r := hn.2
    rwa [dist_eq_norm] at h
  have hex : ∃ n, p (n + 1) ∉ U := by
    by_contra! h
    have hall (n : ℕ) : p n ∈ U := by cases n with
      | zero => simpa [p] using hg
      | succ n => exact h n
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ‖e g - e 1‖) (show (1 : ℝ) < 2 by norm_num)
    exact (not_lt_of_ge ((hgrow n fun j _ ↦ hall j).trans (hsize n (hall n)).le))
      ((div_lt_iff₀ hz).mp hn)
  classical
  let n := Nat.find hex
  have hbefore (j : ℕ) (hj : j ≤ n) : p j ∈ U := by
    cases j with
    | zero => simpa [p] using hg
    | succ j =>
      by_contra hj'
      exact Nat.find_min hex (show j < n by omega) hj'
  exact ⟨n, Nat.find_spec hex,
    (hgrow n fun j hj ↦ hbefore j hj.le).trans (hsize n (hbefore n le_rfl)).le⟩

end Langlands.Geometry.Manifold
