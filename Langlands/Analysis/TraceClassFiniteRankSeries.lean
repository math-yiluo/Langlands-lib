import Langlands.Analysis.LeftModulusFactorizationProof
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith

/-! # The trace-class criterion for finite-rank series -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A norm-sum of finite-rank operators is trace class when the rank-weighted
operator norms are summable. -/
def TraceClassFiniteRankSeriesStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι : Type v) (T : ι → E →L[ℂ] E) (A : E →L[ℂ] E),
    (∀ n, FiniteDimensional ℂ (T n).toLinearMap.range) →
    Summable (fun n => (Module.finrank ℂ (T n).toLinearMap.range : ℝ) * ‖T n‖) →
    HasSum T A → IsTraceClass A

private theorem leftModulus_eq_comp (A : E →L[ℂ] E) :
    ∃ U : E →L[ℂ] E, ‖U‖ ≤ 1 ∧ leftModulus A = A.comp U := by
  let M := leftModulus A
  have hM : M.adjoint = M :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (CFC.sqrt_nonneg (A * star A))).isSelfAdjoint
  have hnorm (x : E) : ‖A.adjoint x‖ ^ 2 = ‖M x‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
      ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right, hM]
    change (inner ℂ x ((A * star A) x)).re = (inner ℂ x ((M * M) x)).re
    rw [show M * M = A * star A from
      CFC.sqrt_mul_sqrt_self _ (mul_star_self_nonneg A)]
  obtain ⟨W, hW, hAW⟩ := leftModulusFactorization E A
  change A = M.comp W at hAW
  have hAadj : A.adjoint = W.adjoint.comp M := by
    simpa only [ContinuousLinearMap.adjoint_comp, hM] using
      congrArg ContinuousLinearMap.adjoint hAW
  have hfac : M = W.comp A.adjoint := by
    ext x
    change M x = W (A.adjoint x)
    have hinner : ⟪M x, W (A.adjoint x)⟫_ℂ = ⟪A.adjoint x, A.adjoint x⟫_ℂ := by
      rw [← W.adjoint_inner_left, ← ContinuousLinearMap.comp_apply, ← hAadj]
    have hle : ‖W (A.adjoint x)‖ ≤ ‖A.adjoint x‖ :=
      (W.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hW)
    have hs : ‖M x - W (A.adjoint x)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), hinner, inner_self_eq_norm_sq]
      linarith [hnorm x, pow_le_pow_left₀ (norm_nonneg _) hle 2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _))))
  exact ⟨W.adjoint, by simpa only [LinearIsometryEquiv.norm_map] using hW, by
    simpa only [hM, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint] using congrArg ContinuousLinearMap.adjoint hfac⟩

omit [CompleteSpace E] in
private theorem sum_norm_inner_mul_le {κ : Type*} {b : κ → E} (hb : Orthonormal ℂ b)
    (s : Finset κ) (x y : E) :
    ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ * ‖⟪b i, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp
  rw [mul_pow]
  refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans ?_
  exact mul_le_mul (hb.sum_inner_products_le x) (hb.sum_inner_products_le y)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem norm_sum_diagonal_comp_le {κ : Type*} {b : κ → E} (hb : Orthonormal ℂ b)
    (s : Finset κ) (T U : E →L[ℂ] E) [FiniteDimensional ℂ T.toLinearMap.range] :
    ‖∑ i ∈ s, ⟪b i, T (U (b i))⟫_ℂ‖ ≤
      (Module.finrank ℂ T.toLinearMap.range : ℝ) * ‖T‖ * ‖U‖ := by
  let W := T.toLinearMap.range
  let T' : E →L[ℂ] W := T.codRestrict W fun x => ⟨x, rfl⟩
  let c := stdOrthonormalBasis ℂ W
  let y (j : Fin (Module.finrank ℂ W)) := U.adjoint (T'.adjoint (c j))
  have hT' : ‖T'‖ ≤ ‖T‖ := T'.opNorm_le_bound (norm_nonneg T) fun x => T.le_opNorm x
  have hexpand (i : κ) : ⟪b i, T (U (b i))⟫_ℂ =
      ∑ j, ⟪b i, (c j : E)⟫_ℂ * ⟪y j, b i⟫_ℂ := by
    change ⟪b i, (T' (U (b i)) : E)⟫_ℂ = _
    rw [← c.sum_repr' (T' (U (b i)))]
    simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_left, y]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hy (j : Fin (Module.finrank ℂ W)) : ‖y j‖ ≤ ‖T‖ * ‖U‖ := by
    calc
      ‖y j‖ ≤ ‖U.adjoint‖ * ‖T'.adjoint (c j)‖ := U.adjoint.le_opNorm _
      _ ≤ ‖U.adjoint‖ * (‖T'.adjoint‖ * ‖c j‖) :=
        mul_le_mul_of_nonneg_left (T'.adjoint.le_opNorm _) (norm_nonneg _)
      _ = ‖T'‖ * ‖U‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
          c.orthonormal.norm_eq_one, mul_one, mul_comm]
      _ ≤ ‖T‖ * ‖U‖ := mul_le_mul_of_nonneg_right hT' (norm_nonneg _)
  calc
    ‖∑ i ∈ s, ⟪b i, T (U (b i))⟫_ℂ‖ =
        ‖∑ j, ∑ i ∈ s, ⟪b i, (c j : E)⟫_ℂ * ⟪y j, b i⟫_ℂ‖ := by
      simp only [hexpand]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, ‖∑ i ∈ s, ⟪b i, (c j : E)⟫_ℂ * ⟪y j, b i⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℂ W), ‖T‖ * ‖U‖ := by
      refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_inner_symm (y j)]
      calc
        ∑ i ∈ s, ‖⟪b i, (c j : E)⟫_ℂ‖ * ‖⟪b i, y j⟫_ℂ‖ ≤ ‖(c j : E)‖ * ‖y j‖ :=
          sum_norm_inner_mul_le hb s _ _
        _ ≤ ‖T‖ * ‖U‖ := by
          change ‖c j‖ * ‖y j‖ ≤ _
          rw [c.orthonormal.norm_eq_one, one_mul]
          exact hy j
    _ = _ := by simp [W, mul_assoc]

private def sumDiagonalComp {κ : Type*} (b : κ → E) (s : Finset κ) (U : E →L[ℂ] E) :
    (E →L[ℂ] E) →L[ℂ] ℂ :=
  ∑ i ∈ s, (innerSL ℂ (b i)).comp (ContinuousLinearMap.apply ℂ E (U (b i)))

/-- The finite-rank series criterion for trace class. -/
theorem traceClassFiniteRankSeries : TraceClassFiniteRankSeriesStatement.{u, v} := by
  intro E _ _ _ ι T A hT hbound hsum
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ E
  obtain ⟨U, hU, hmodulus⟩ := leftModulus_eq_comp A
  let weight (j : ι) := (Module.finrank ℂ (T j).toLinearMap.range : ℝ) * ‖T j‖
  refine ⟨κ, b, summable_of_sum_le (c := ∑' j, weight j) (fun i => ?_) (fun s => ?_)⟩
  · exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (CFC.sqrt_nonneg (A * star A))).re_inner_nonneg_right _
  · let L := sumDiagonalComp b s U
    have hle (j : ι) : ‖L (T j)‖ ≤ weight j := by
      let : FiniteDimensional ℂ (T j).toLinearMap.range := hT j
      have h := norm_sum_diagonal_comp_le b.orthonormal s (T j) U
      have hL : L (T j) = ∑ i ∈ s, ⟪b i, T j (U (b i))⟫_ℂ := by
        simp [L, sumDiagonalComp]
      rw [hL]
      exact h.trans (mul_le_of_le_one_right (by positivity) hU)
    have hLs : Summable (fun j => ‖L (T j)‖) :=
      hbound.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    have hsumL : HasSum (fun j => L (T j)) (L A) := hsum.mapL L
    have hnorm : ‖L A‖ ≤ ∑' j, weight j := by
      rw [← hsumL.tsum_eq]
      exact (norm_tsum_le_tsum_norm hLs).trans (hLs.tsum_le_tsum hle hbound)
    have hdiag : (L A).re = ∑ i ∈ s, (inner ℂ (b i) (leftModulus A (b i))).re := by
      simp [L, sumDiagonalComp, hmodulus, Complex.re_sum]
    rw [← hdiag]
    exact (Complex.re_le_norm _).trans hnorm

end Langlands.Analysis.OperatorIdeals
