import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! # Operator norm bounds from evaluation on a basis -/

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.Analysis

/-- The values of a multilinear map are bounded in terms of its values on basis tuples. -/
theorem multilinear_apply_le_of_basis_apply_le
    {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Module.Basis κ ℝ E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : MultilinearMap ℝ (fun _ : ι => E) F)
      (M : ℝ), 0 ≤ M → (∀ j : ι → κ, ‖T (fun i => b (j i))‖ ≤ M) →
        ∀ x, ‖T x‖ ≤ (K * M) * ∏ i, ‖x i‖ := by
  classical
  let C := ∑ j : κ, ‖(b.coord j).toContinuousLinearMap‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨∏ _ : ι, C, Finset.prod_nonneg (fun _ _ => hC), fun T M hM hT x => ?_⟩
  have hexpand : T x = ∑ j : ι → κ,
      (∏ i, b.repr (x i) (j i)) • T (fun i => b (j i)) := by
    simpa only [b.sum_repr, T.map_smul_univ] using
      (T.map_sum (g := fun i j => b.repr (x i) j • b j))
  rw [hexpand]
  calc
    ‖∑ j : ι → κ, (∏ i, b.repr (x i) (j i)) • T (fun i => b (j i))‖ ≤
        ∑ j : ι → κ, (∏ i, ‖b.repr (x i) (j i)‖) * M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, norm_prod]
      gcongr
      exact hT j
    _ = (∏ i, ∑ j : κ, ‖b.repr (x i) j‖) * M := by
      rw [← Finset.sum_mul, Fintype.prod_sum]
    _ ≤ (∏ i, C * ‖x i‖) * M := by
      refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i _ => ?_) hM
      unfold C
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => (b.coord j).toContinuousLinearMap.le_opNorm (x i)
    _ = ((∏ _ : ι, C) * M) * ∏ i, ‖x i‖ := by rw [Finset.prod_mul_distrib]; ring

/-- The operator norm of a continuous multilinear map is bounded by its basis evaluations. -/
theorem multilinear_norm_le_of_basis_apply_le
    {ι κ E F : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Module.Basis κ ℝ E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ContinuousMultilinearMap ℝ (fun _ : ι => E) F)
      (M : ℝ), 0 ≤ M → (∀ j : ι → κ, ‖T (fun i => b (j i))‖ ≤ M) → ‖T‖ ≤ K * M := by
  obtain ⟨K, hK, hbound⟩ :=
    multilinear_apply_le_of_basis_apply_le (ι := ι) (F := F) b
  exact ⟨K, hK, fun T M hM hT =>
    ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hK hM)
      (hbound T.toMultilinearMap M hM hT)⟩

end Langlands.Analysis
