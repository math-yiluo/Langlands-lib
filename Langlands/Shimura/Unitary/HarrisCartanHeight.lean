import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Squared Hilbert–Schmidt height of a normal conjugacy representative -/

noncomputable section

open Matrix
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "M" => Matrix (Fin n) (Fin n) ℂ

private theorem opNorm_sq_le_sum_entry_norm_sq (A : M) :
    ‖A‖ ^ 2 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  let S : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  change ‖A‖ ^ 2 ≤ S
  rw [← Real.sq_sqrt hS]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hS, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, S, Finset.sum_mul,
    EuclideanSpace.norm_sq_eq v]
  apply Finset.sum_le_sum
  intro i _
  calc
    ‖∑ j, A i j * v j‖ ^ 2 ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      simpa only [norm_mul] using norm_sum_le (s := Finset.univ) (fun j => A i j * v j)
    _ ≤ (∑ j, ‖A i j‖ ^ 2) * ∑ j, ‖v j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := Finset.sum_mul ..

private theorem sum_entry_norm_sq_le_card_mul_opNorm_sq (A : M) :
    (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ (n : ℝ) * ‖A‖ ^ 2 := by
  rw [Finset.sum_comm]
  calc
    (∑ j, ∑ i, ‖A i j‖ ^ 2) ≤ ∑ _j : Fin n, ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
      have hv : ‖v‖ = 1 := by simp [v, PiLp.toLp_single, PiLp.norm_single]
      let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
      have h := T.le_opNorm v
      change ‖T v‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * ‖v‖ at h
      rw [Matrix.l2_opNorm_toEuclideanCLM, hv, mul_one] at h
      have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa only [T, Matrix.ofLp_toEuclideanCLM, v, WithLp.ofLp_toLp,
        Matrix.mulVec_single_one, Matrix.col_apply] using hsq
    _ = _ := by simp [nsmul_eq_mul]

private theorem opNorm_le_of_isConj_of_isStarNormal {x y : Mˣ}
    (hxy : IsConj x y) (hy : IsStarNormal y.val) : ‖y.val‖ ≤ ‖x.val‖ := by
  let : IsStarNormal y.val := hy
  obtain ⟨u, hu⟩ := isConj_iff.mp hxy
  have hval : (u : M) * (x : M) * ((u⁻¹ : Mˣ) : M) = (y : M) := congrArg Units.val hu
  have hspec : spectrum ℂ y.val = spectrum ℂ x.val := by
    rw [← hval, spectrum.units_conjugate]
  have hr := spectralRadius_le_nnnorm (𝕜 := ℂ) x.val
  rw [← show spectralRadius ℂ y.val = spectralRadius ℂ x.val by
        simp only [spectralRadius_eq_of_unital, hspec],
    IsStarNormal.spectralRadius_eq_nnnorm] at hr
  exact ENNReal.coe_le_coe.mp hr

/-- In a complex matrix conjugacy class, a normal representative has squared Hilbert–Schmidt
height at most the dimension times the height of any given representative. -/
def HarrisCartanHeightBoundStatement : Prop :=
  ∀ (n : ℕ) (x y : (Matrix (Fin n) (Fin n) ℂ)ˣ), IsConj x y → IsStarNormal y.val →
    (∑ i, ∑ j, ‖y.val i j‖ ^ 2) ≤ (n : ℝ) * ∑ i, ∑ j, ‖x.val i j‖ ^ 2

theorem harrisCartanHeightBound : HarrisCartanHeightBoundStatement := by
  intro n x y hxy hy
  calc
    (∑ i, ∑ j, ‖y.val i j‖ ^ 2) ≤ (n : ℝ) * ‖y.val‖ ^ 2 :=
      sum_entry_norm_sq_le_card_mul_opNorm_sq _
    _ ≤ (n : ℝ) * ‖x.val‖ ^ 2 := by
      gcongr
      exact opNorm_le_of_isConj_of_isStarNormal hxy hy
    _ ≤ (n : ℝ) * ∑ i, ∑ j, ‖x.val i j‖ ^ 2 := by
      gcongr
      exact opNorm_sq_le_sum_entry_norm_sq _

end Langlands.Shimura
