import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.LeftRightNhds

/-! # Shrinking exponential-coordinate boxes -/

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

set_option autoImplicit false

namespace Langlands.LinearLieGroup

private theorem volume_real_ball_zero_fin (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    volume.real (ball (0 : Fin d → ℝ) ε) = (2 * ε) ^ d := by
  rw [measureReal_def, ball_pi _ hε]
  simp_rw [Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add]
  simpa only [sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Real.volume_pi_Ioo_toReal (a := fun _ : Fin d => -ε) (b := fun _ => ε) (fun _ => by linarith))

/-- The mean of a continuous real density over the coordinate cube tends to
the density at its centre, including in dimension zero. -/
theorem tendsto_average_ball_zero_fin (d : ℕ) {ρ : (Fin d → ℝ) → ℝ}
    {r : ℝ} (hr : 0 < r) (hρ : ContinuousOn ρ (ball 0 r)) :
    Tendsto (fun ε : ℝ => (∫ x in ball (0 : Fin d → ℝ) ε, ρ x) / (2 * ε) ^ d)
      (𝓝[>] 0) (𝓝 (ρ 0)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hρ₀ := hρ.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨δ, hδ, hρδ⟩ :=
    Metric.continuousAt_iff.mp hρ₀ (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hr)] with ε hε
  let U := ball (0 : Fin d → ℝ) ε
  let b := (2 * ε) ^ d
  have hb : 0 < b := pow_pos (mul_pos (by norm_num) hε.1) _
  have hvol : volume.real U = b := volume_real_ball_zero_fin d hε.1
  have hfinite : volume U < ∞ :=
    lt_of_le_of_lt (measure_mono ball_subset_closedBall)
      (isCompact_closedBall (0 : Fin d → ℝ) ε).measure_lt_top
  have hεr : closedBall (0 : Fin d → ℝ) ε ⊆ ball 0 r :=
    closedBall_subset_ball (hε.2.trans_le (min_le_right _ _))
  have hρint : IntegrableOn ρ U :=
    (hρ.mono hεr).integrableOn_of_subset_isCompact
      (isCompact_closedBall (0 : Fin d → ℝ) ε) measurableSet_ball ball_subset_closedBall hfinite.ne
  have hc : IntegrableOn (fun _ : Fin d → ℝ => ρ 0) U := integrableOn_const hfinite.ne
  have hbound :
      ‖∫ x in U, (ρ x - ρ 0)‖ ≤ (η / 2) * b := by
    rw [← hvol]
    apply norm_setIntegral_le_of_norm_le_const hfinite
    intro x hx
    exact (hρδ ((mem_ball.mp hx).trans (hε.2.trans_le (min_le_left _ _)))).le
  have hdiff : ((∫ x in U, ρ x) / b - ρ 0) = (∫ x in U, (ρ x - ρ 0)) / b := by
    rw [integral_sub hρint hc, setIntegral_const, hvol, smul_eq_mul]
    field_simp
  change dist ((∫ x in U, ρ x) / b) (ρ 0) < η
  rw [dist_eq_norm, hdiff, norm_div, Real.norm_of_nonneg hb.le]
  exact ((div_le_iff₀ hb).mpr hbound).trans_lt (half_lt_self hη)

end Langlands.LinearLieGroup
