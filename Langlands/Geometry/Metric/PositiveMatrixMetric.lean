import Langlands.Geometry.Metric.PositiveMatrixLogComparison
import Langlands.Geometry.Metric.KPDefinitions
import Mathlib.Analysis.Normed.Ring.Units

/-! # The complete nonpositively curved metric on the real positive cone -/

noncomputable section

open Filter Matrix NormedSpace
open scoped Matrix.Norms.Frobenius Topology

namespace Langlands.Geometry.Metric.PositiveMatrix

variable {n : Type} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

theorem logDistance_power (A : PositiveMatrix n) (s t : ℝ) :
    logDistance (power A s) (power A t) = |t - s| * ‖A.log‖ := by
  rw [← logDistance_congr (power A (-s / 2)).unit (power A s) (power A t),
    congr_power_shift, congr_power_shift, sub_self, power_zero, logDistance_one,
    log_power, norm_smul, Real.norm_eq_abs]

private theorem logDistance_comm (A B : PositiveMatrix n) : logDistance A B = logDistance B A := by
  rw [← logDistance_congr (root A)⁻¹ A B, ← logDistance_congr (root A)⁻¹ B A]
  change logDistance (relative A A) (relative A B) = logDistance (relative A B) (relative A A)
  rw [relative_self, logDistance_one]
  nth_rw 2 [← power_one (relative A B)]
  rw [← power_zero (relative A B), logDistance_power]
  norm_num

private theorem logDistance_triangle (A B C : PositiveMatrix n) :
    logDistance A C ≤ logDistance A B + logDistance B C := by
  rw [← logDistance_congr (root A)⁻¹ A C, ← logDistance_congr (root A)⁻¹ A B,
    ← logDistance_congr (root A)⁻¹ B C]
  change logDistance (relative A A) (relative A C) ≤
    logDistance (relative A A) (relative A B) + logDistance (relative A B) (relative A C)
  rw [relative_self, logDistance_one, logDistance_one]
  let X := (relative A B).log
  let Y := (relative A C).log
  have h : X + (Y - X) = Y := by abel
  change ‖Y‖ ≤ ‖X‖ + logDistance (relative A B) (relative A C)
  calc
    ‖Y‖ = ‖X + (Y - X)‖ := congrArg norm h.symm
    _ ≤ ‖X‖ + ‖Y - X‖ := norm_add_le X (Y - X)
    _ ≤ _ := add_le_add_right (norm_log_sub_le_logDistance (relative A B) (relative A C)) ‖X‖

/-- The affine-invariant metric on the positive definite cone. -/
instance metricSpace : MetricSpace (PositiveMatrix n) where
  dist := logDistance
  dist_self A := by simp [logDistance]
  dist_comm := logDistance_comm
  dist_triangle := logDistance_triangle
  eq_of_dist_eq_zero {A B} h := by
    change logDistance A B = 0 at h
    apply log_injective
    have hb := norm_log_sub_le_logDistance A B
    rw [h] at hb
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))).symm

@[simp] theorem dist_eq_logDistance (A B : PositiveMatrix n) : dist A B = logDistance A B := rfl

/-- Congruence by any matrix unit is an isometry for the affine-invariant metric. -/
theorem isometry_congr (g : GL n ℝ) : Isometry (congr g : PositiveMatrix n → PositiveMatrix n) :=
  Isometry.of_dist_eq (logDistance_congr g)

/-- The positive-power segment has constant speed with respect to the affine-invariant metric. -/
theorem dist_segment (A B : PositiveMatrix n) (s t : ℝ) :
    dist (segment A B s) (segment A B t) = |t - s| * dist A B := by
  rw [dist_eq_logDistance, dist_eq_logDistance, segment, segment, logDistance_congr,
    logDistance_power]
  rfl

private theorem norm_sub_sq_add_norm_add_sq (X Y : Mat) :
    ‖X - Y‖ ^ 2 + ‖X + Y‖ ^ 2 = 2 * ‖X‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
  simp only [norm_sq_eq_sum, Matrix.sub_apply, Matrix.add_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The geometric midpoint satisfies the semi-parallelogram inequality. -/
theorem isNPCMidpoint_segment (A B : PositiveMatrix n) :
    KP.IsNPCMidpoint A B (segment A B (1 / 2)) := by
  intro Z
  let C := relative A B
  let g := (power C (-(1 / 2) / 2)).unit * (root A)⁻¹
  have h (t : ℝ) : congr g (segment A B t) = power C (t - 1 / 2) := by
    change congr (_ * _) (congr (root A) (power C t)) = _
    rw [congr_mul, ← congr_mul (root A)⁻¹, inv_mul_cancel, congr_one_left, congr_power_shift]
  have hA : congr g A = power C (-(1 / 2)) := by simpa using h 0
  have hB : congr g B = power C (1 / 2) := by
    rw [← segment_one A B, ← show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact h 1
  have hm : congr g (segment A B (1 / 2)) = 1 := by simpa using h (1 / 2)
  let W := congr g Z
  have h₁ := norm_log_sub_le_logDistance (power C (-(1 / 2))) W
  have h₂ := norm_log_sub_le_logDistance (power C (1 / 2)) W
  rw [log_power, neg_smul, sub_neg_eq_add] at h₁
  rw [log_power] at h₂
  have h₁' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h₁
  have h₂' := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h₂
  change ‖W.log + (1 / 2 : ℝ) • C.log‖ ^ 2 ≤ logDistance (power C (-(1 / 2))) W ^ 2 at h₁'
  change ‖W.log - (1 / 2 : ℝ) • C.log‖ ^ 2 ≤ logDistance (power C (1 / 2)) W ^ 2 at h₂'
  have hs := norm_sub_sq_add_norm_add_sq W.log ((1 / 2 : ℝ) • C.log)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
  simp only [dist_eq_logDistance]
  rw [← logDistance_congr g (segment A B (1 / 2)) Z, ← logDistance_congr g A B,
    ← logDistance_congr g A Z, ← logDistance_congr g B Z, hA, hB, hm, logDistance_one,
    logDistance_power]
  change 2 * ‖W.log‖ ^ 2 + (1 / 2) * (|(1 / 2 : ℝ) - -(1 / 2)| * ‖C.log‖) ^ 2 ≤
    logDistance (power C (-(1 / 2))) W ^ 2 + logDistance (power C (1 / 2)) W ^ 2
  norm_num
  nlinarith only [h₁', h₂', hs]

/-- The positive definite cone has nonpositive curvature in the sense of the semi-parallelogram law. -/
theorem isNonpositivelyCurved : KP.IsNonpositivelyCurved (PositiveMatrix n) :=
  fun A B => ⟨segment A B (1 / 2), isNPCMidpoint_segment A B⟩

/-- The matrix logarithm is 1-Lipschitz for the affine-invariant metric and Frobenius norm. -/
theorem lipschitz_log : LipschitzWith 1 (log : PositiveMatrix n → Mat) := by
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [dist_comm (A.log), dist_eq_norm]
  simpa only [NNReal.coe_one, one_mul, dist_eq_logDistance] using norm_log_sub_le_logDistance A B

set_option backward.isDefEq.respectTransparency false in
/-- The affine-invariant metric topology makes the underlying matrix map continuous. -/
theorem continuous_matrix : Continuous (matrix : PositiveMatrix n → Mat) := by
  simpa only [Function.comp_def, exp_log] using
    (NormedSpace.exp_continuous : Continuous (exp : Mat → Mat)).comp lipschitz_log.continuous

open scoped Matrix.Norms.L2Operator in
private theorem tendsto_log_relative {ι : Type*} {l : Filter ι} {f : ι → PositiveMatrix n}
    {A : PositiveMatrix n} (hf : Tendsto (fun i => (f i).matrix) l (𝓝 A.matrix)) :
    Tendsto (fun i => (relative A (f i)).log) l (𝓝 (0 : Mat)) := by
  have ht : Tendsto (fun i => (relative A (f i)).matrix) l (𝓝 (1 : Mat)) := by
    have ht' := (tendsto_const_nhds (x := ((root A)⁻¹).val)).mul hf |>.mul
      (tendsto_const_nhds (x := star ((root A)⁻¹).val))
    change Tendsto (fun i => (relative A (f i)).matrix) l (𝓝 (relative A A).matrix) at ht'
    simpa only [relative_self, matrix_one] using ht'
  have hlog := CFC.continuousOn_log (A := Mat) (1 : Mat) (show (1 : Mat) ∈
    {a : Mat | IsSelfAdjoint a ∧ IsUnit a} from ⟨IsSelfAdjoint.one _, isUnit_one⟩)
  have hh := hlog.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
    (Eventually.of_forall fun i => ⟨(relative A (f i)).posDef.isHermitian.isSelfAdjoint,
      (relative A (f i)).unit.isUnit⟩))
  simpa only [Function.comp_def, CFC.log_one, log] using hh

/-- Convergence of underlying matrices to a positive definite limit implies metric convergence. -/
theorem tendsto_of_matrix_tendsto {ι : Type*} {l : Filter ι} {f : ι → PositiveMatrix n}
    {A : PositiveMatrix n} (hf : Tendsto (fun i => (f i).matrix) l (𝓝 A.matrix)) :
    Tendsto f l (𝓝 A) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [← dist_comm A, dist_eq_logDistance, logDistance, norm_zero] using
    (tendsto_log_relative hf).norm

set_option backward.isDefEq.respectTransparency false in
/-- The map to matrix units is continuous for the affine-invariant metric. -/
theorem continuous_unit : Continuous (unit : PositiveMatrix n → GL n ℝ) :=
  Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr continuous_matrix

/-- On the positive cone the affine-invariant metric induces the matrix topology. -/
theorem isEmbedding_matrix : Topology.IsEmbedding (matrix : PositiveMatrix n → Mat) := by
  refine ⟨Topology.isInducing_iff_nhds.mpr fun A => le_antisymm ?_ ?_, fun _ _ => ext_matrix⟩
  · exact continuous_matrix.continuousAt.le_comap
  · exact tendsto_of_matrix_tendsto (A := A) tendsto_comap

set_option backward.isDefEq.respectTransparency false in
instance completeSpace : CompleteSpace (PositiveMatrix n) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete (lipschitz_log.uniformContinuous.comp_cauchySeq hf)
  have hc : IsClosed {X : Mat | IsSelfAdjoint X} := isClosed_eq continuous_star continuous_id
  have hs : IsSelfAdjoint X := hc.mem_of_tendsto hX (Eventually.of_forall fun k => (f k).log_isSelfAdjoint)
  refine ⟨ofLog X hs, tendsto_of_matrix_tendsto ?_⟩
  simpa only [Function.comp_def, exp_log, matrix_ofLog] using hX.exp

end Langlands.Geometry.Metric.PositiveMatrix
