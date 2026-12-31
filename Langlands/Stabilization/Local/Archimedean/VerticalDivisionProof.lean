import Langlands.Stabilization.Local.Archimedean.VerticalDivision

/-! # Removing an affine factor by a transverse disk -/

noncomputable section
open Metric Set
namespace Langlands.Stabilization.Local.Archimedean

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : Type*} [NormedAddCommGroup E] [LocallyCompactSpace E]
  {re : V →+ E} {U : Set E} {F : V → ℂ}

/-- Remove a single affine factor, with a disk radius uniform over each compact base. -/
private lemma tube_one (hre : Continuous re) (ho : IsOpen U)
    (hf : ∀ z, re z ∈ U → AnalyticAt ℂ F z) (a : TubeFactor V)
    (h : RapidOnTubes re U (fun z => a.value z * F z)) : RapidOnTubes re U F := by
  intro K hK hKU N
  obtain ⟨d, hd, hdU⟩ := hK.exists_cthickening_subset_open ho hKU
  obtain ⟨b, hb, hbK⟩ := hK.exists_isCompact_cthickening
  let L := cthickening (min d b) K
  have hL : IsCompact L := hbK.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right d b) K)
  have hLU : L ⊆ U := (cthickening_mono (min_le_left d b) K).trans hdU
  obtain ⟨C, hC⟩ := h L hL hLU N
  obtain ⟨v, hv⟩ : ∃ v, a.linear v ≠ 0 := by
    by_contra! he
    exact a.ne (ContinuousLinearMap.ext he)
  have hcont : Continuous (fun t : ℂ => re (t • v)) := hre.comp (continuous_id.smul continuous_const)
  obtain ⟨δ, hδ, hsmall⟩ := continuousAt_iff.mp (hcont.continuousAt (x := 0)) (min d b) (lt_min hd hb)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let m := r * ‖a.linear v‖ / 2
  have hm : 0 < m := half_pos (mul_pos hr (norm_pos_iff.mpr hv))
  let B := 1 + r * ‖v‖
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B ^ N * C / m, ?_⟩
  intro z hz
  have inside (t : ℂ) (ht : ‖t‖ ≤ r) : re (z + t • v) ∈ L := by
    apply mem_cthickening_of_dist_le _ _ _ _ hz
    rw [map_add, dist_eq_norm, add_sub_cancel_left]
    have he := hsmall (x := t) (by rw [dist_zero_right]; exact ht.trans_lt (half_lt_self hδ))
    simpa using he.le
  -- Compare the center with a point of the disk where division is uniformly bounded.
  have good : ∃ t : ℂ, ‖t‖ ≤ r ∧ m ≤ ‖a.value (z + t • v)‖ ∧
      ‖F z‖ ≤ ‖F (z + t • v)‖ := by
    by_cases hz' : m ≤ ‖a.value z‖
    · exact ⟨0, by simpa using hr.le, by simpa using hz', by simp⟩
    let g := fun t : ℂ => F (z + t • v)
    have hg : DifferentiableOn ℂ g (closure (ball (0 : ℂ) r)) := by
      rw [closure_ball _ hr.ne']
      intro t ht
      have ht' : ‖t‖ ≤ r := by simpa using ht
      have line : Differentiable ℂ (fun t : ℂ => z + t • v) :=
        (differentiable_id.smul_const v).const_add z
      exact ((hf _ (hLU (inside t ht'))).differentiableAt.comp t (line t)).differentiableWithinAt
    obtain ⟨t, ht, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
      ⟨0, mem_ball_self hr⟩ hg.diffContOnCl
    rw [frontier_ball _ hr.ne', mem_sphere, dist_zero_right] at ht
    refine ⟨t, ht.le, ?_, ?_⟩
    · have hv' : a.value (z + t • v) - a.value z = t * a.linear v := by
        simp [TubeFactor.value]
      have ha := norm_sub_le (a.value (z + t • v)) (a.value z)
      rw [hv', norm_mul, ht] at ha
      unfold m at *
      linarith
    · have hl : ‖g 0‖ ≤ ‖g t‖ := hmax (subset_closure (mem_ball_self hr))
      simpa [g] using hl
  obtain ⟨t, ht, ha, hf'⟩ := good
  let w := z + t • v
  have hw : 1 + ‖z‖ ≤ B * (1 + ‖w‖) := by
    have he := norm_le_norm_add_norm_sub w z
    rw [show w - z = t • v by unfold w; abel, norm_smul] at he
    unfold B
    nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg v),
      mul_nonneg (mul_nonneg hr.le (norm_nonneg v)) (norm_nonneg w)]
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ ((B * (1 + ‖w‖)) ^ N * ‖F w‖) * ‖a.value w‖ := by
      gcongr
    _ = B ^ N * ((1 + ‖w‖) ^ N * ‖a.value w * F w‖) := by rw [mul_pow, norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC w (inside t ht)) (pow_nonneg hB _)

/-- Rapid decay on compact subtubes descends through a finite product of affine factors. -/
theorem verticalDivision : VerticalDivisionStatement := by
  intro V _ _ E _ _ re hre U ho F hf L
  induction L generalizing F with
  | nil => simp [tubeProduct]
  | cons a L ih =>
    intro h
    apply tube_one hre ho hf a
    apply ih _ (fun z hz => ((a.linear.analyticAt z).add analyticAt_const).mul (hf z hz))
    simpa [tubeProduct, TubeFactor.value, mul_assoc, mul_left_comm, mul_comm] using h

end Langlands.Stabilization.Local.Archimedean
