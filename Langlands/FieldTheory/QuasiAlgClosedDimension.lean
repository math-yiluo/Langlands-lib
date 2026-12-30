import Langlands.FieldTheory.DimensionLEOne
import WeilConjectures.FieldTheory.Cr

/-! # Norms over quasi-algebraically closed fields -/

open MvPolynomial

namespace Langlands.FieldTheory

universe u

/-- A finite field extension of a C₁ field has surjective norm on units. -/
theorem surjective_norm_of_quasiAlgClosed (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsQuasiAlgClosed K] :
    Function.Surjective (Units.map (Algebra.norm K : L →* K)) := by
  classical
  intro a
  let n := Module.finrank K L
  let b := Module.finBasis K L
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n)) K) := fun i j =>
    ∑ k, C (Algebra.leftMulMatrix b (b k) i j) * X (some k)
  have hM : M.det.IsHomogeneous n := by
    have h : ∀ i j, (M i j).IsHomogeneous 1 := fun i j =>
      IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ _
    simpa using IsHomogeneous.det h
  have hN (y : Option (Fin n) → K) :
      eval y M.det = Algebra.norm K (∑ k, y (some k) • b k) := by
    rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
    congr 1
    ext i j
    change eval y (M i j) = _
    simp only [M, map_sum, map_mul, eval_C,
      eval_X, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact mul_comm _ _
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨y, hy, hz⟩ := IsCField.exists_ne_zero_and_eval_eq_zero_of_finite (r := 1) _
    (hM.sub (isHomogeneous_C_mul_X_pow (a : K) none n)) hn (by simp [Nat.card_eq_fintype_card])
  let z := ∑ k, y (some k) • b k
  have he : Algebra.norm K z = (a : K) * y none ^ n := by
    simpa only [map_sub, hN, map_mul, eval_C, map_pow, eval_X, sub_eq_zero] using hz
  have ht : y none ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne', mul_zero, Algebra.norm_eq_zero_iff] at he
    apply hy
    funext i
    cases i with
    | none => exact h
    | some i =>
      have hi := congrArg (fun v => b.repr v i) he
      simpa [z, Finsupp.single_apply] using hi
  have hu := pow_ne_zero n ht
  have hne : z ≠ 0 := by
    apply (Algebra.norm_ne_zero_iff (R := K)).mp
    rw [he]
    exact mul_ne_zero a.ne_zero hu
  refine ⟨Units.mk0 (z / algebraMap K L (y none))
    (div_ne_zero hne ((map_ne_zero _).mpr ht)), Units.ext ?_⟩
  change Algebra.norm K (z / algebraMap K L (y none)) = (a : K)
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, he, Algebra.norm_algebraMap,
    ← div_eq_mul_inv, mul_div_cancel_right₀ _ hu]

/-- The field dimension criterion for C₁ fields, including imperfect fields. -/
theorem hasDimensionLEOne_of_quasiAlgClosed (K : Type u) [Field K] [IsQuasiAlgClosed K] :
    HasDimensionLEOne K := by
  intro E _ _ _ _ L _ _ _ _
  have := IsQuasiAlgClosed.of_finiteDimensional K E
  exact surjective_norm_of_quasiAlgClosed E L

end Langlands.FieldTheory
