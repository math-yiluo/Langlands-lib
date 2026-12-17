import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Real Metric Set
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace Langlands.KazhdanPatterson.RankTwoMoments

/-- Square summable common majorants for values at the origin and difference
quotients based there on the unit interval. -/
def SquareLocal {I : Type*} (u : I → ℝ → ℂ) : Prop :=
  ∃ B : I → ℝ, Summable (fun i => B i ^ 2) ∧ ∀ i, ‖u i 0‖ ≤ B i ∧
    ∀ t, |t| ≤ 1 → ‖u i t - u i 0‖ ≤ B i * |t|

private theorem sq_average_le (f : ℂ → ℝ) (hf : Continuous f) :
    circleAverage f 0 2 ^ 2 ≤ circleAverage (fun z => f z ^ 2) 0 2 := by
  let a := circleAverage f 0 2
  have hl : Continuous (fun z => (2 * a) • f z) := by fun_prop
  have hr : Continuous (fun z => f z ^ 2 + a ^ 2) := (hf.pow 2).add continuous_const
  have h := circleAverage_mono (c := 0) (R := 2) hl.continuousOn.circleIntegrable'
    hr.continuousOn.circleIntegrable' (fun z _ => by
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (f z - a)])
  rw [circleAverage_fun_smul, smul_eq_mul, circleAverage_fun_add
    (show Continuous (fun z => f z ^ 2) by fun_prop).continuousOn.circleIntegrable' continuous_const.continuousOn.circleIntegrable',
    circleAverage_const] at h
  dsimp only [a] at h
  linarith

private theorem average_line_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖f w - f 0‖ ≤ circleAverage (fun z => ‖f z‖) 0 2 * ‖w‖ := by
  let g (z : ℂ) := ((z - 0) / (z - w)) • f z
  have hm : w ∈ ball (0 : ℂ) |(2:ℝ)| := by
    rw [mem_ball, dist_zero_right, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have hl (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |(2:ℝ)|) : 1 ≤ ‖z - w‖ := by
    rw [mem_sphere, dist_zero_right, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hz
    linarith [norm_sub_norm_le z w]
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |(2:ℝ)|) : z - w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hl z hz))
  have hg : ContinuousOn g (sphere (0 : ℂ) |(2:ℝ)|) :=
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      hn).smul hf.continuous.continuousOn
  have hg' : circleAverage g 0 2 = f w := hf.diffContOnCl.circleAverage_smul_div hm
  have hf' : circleAverage f 0 2 = f 0 := hf.diffContOnCl.circleAverage
  have hfc := hf.continuous
  rw [← hg', ← hf', ← circleAverage_fun_sub hg.circleIntegrable'
    hfc.continuousOn.circleIntegrable', mul_comm, ← smul_eq_mul, ← circleAverage_fun_smul]
  refine norm_circleAverage_le_circleAverage_norm.trans (circleAverage_mono
    (hg.sub hfc.continuousOn).norm.circleIntegrable'
    (show Continuous (fun z => ‖w‖ • ‖f z‖) by fun_prop).continuousOn.circleIntegrable' ?_)
  intro z hz
  change ‖g z - f z‖ ≤ ‖w‖ * ‖f z‖
  have he : g z - f z = (w / (z - w)) * f z := by
    dsimp only [g, smul_eq_mul]
    field_simp [hn z hz]
    ring
  rw [he, norm_mul, norm_div]
  exact mul_le_mul_of_nonneg_right (div_le_self (norm_nonneg _) (hl z hz)) (norm_nonneg _)

/-- A uniform finite-sum square bound on the circle of radius two yields a
single square summable family of local estimates on the real diameter. -/
theorem SquareLocal.of_circle {I : Type*} {f : I → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i))
    {M : ℝ} (hM : ∀ z : ℂ, ‖z‖ = 2 → ∀ s : Finset I, ∑ i ∈ s, ‖f i z‖ ^ 2 ≤ M) :
    SquareLocal (fun i t => f i t) := by
  let B (i : I) := circleAverage (fun z => ‖f i z‖) 0 2
  refine ⟨B, summable_of_sum_le (c := M) (fun i => sq_nonneg _) ?_, fun i => ⟨?_, ?_⟩⟩
  · intro s
    refine (Finset.sum_le_sum (s := s) (fun i _ => sq_average_le _ (hf i).continuous.norm)).trans ?_
    rw [← circleAverage_fun_sum (f := fun i z => ‖f i z‖ ^ 2)
      (fun i _ => ((hf i).continuous.norm.pow 2).continuousOn.circleIntegrable')]
    apply circleAverage_mono_on_of_le_circle
    · exact (continuous_finsetSum _ fun i _ => (hf i).continuous.norm.pow 2).continuousOn.circleIntegrable'
    · intro z hz
      rw [mem_sphere, dist_zero_right, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hz
      exact hM z hz s
  · have he : circleAverage (f i) 0 2 = f i 0 := (hf i).diffContOnCl.circleAverage
    simp only [Complex.ofReal_zero, ← he]
    exact norm_circleAverage_le_circleAverage_norm
  · intro t ht
    simpa only [B, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_zero] using
      average_line_bound (hf i) (t : ℂ) (by simpa using ht)

end Langlands.KazhdanPatterson.RankTwoMoments
