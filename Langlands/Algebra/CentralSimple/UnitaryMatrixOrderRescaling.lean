import Langlands.Algebra.CentralSimple.UnitaryMatrixOrder

/-! # Integral rescaling of a matrix normalizing the matrix order -/

noncomputable section

open Module Matrix

namespace Langlands.CentralSimple.UnitaryMatrixOrder

variable {L : Type*} [Field L] {d : ℕ}

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

/-- If conjugation by `H` preserves the integrality of the matrix units, a scalar
rescaling makes both `H` and its inverse entrywise integral. -/
theorem exists_integral_rescaling [Nonempty (Fin d)]
    (H : (Matrix (Fin d) (Fin d) L)ˣ)
    (hint : ∀ i j r s,
      v (((↑H⁻¹ : Matrix (Fin d) (Fin d) L) * Matrix.single i j (1 : L) *
        (H : Matrix (Fin d) (Fin d) L) : Matrix (Fin d) (Fin d) L) r s) ≤ 1) :
    ∃ a : L, a ≠ 0 ∧
      (∀ r s, v ((a⁻¹ • (H : Matrix (Fin d) (Fin d) L)) r s) ≤ 1) ∧
      (∀ r s, v ((a • (↑H⁻¹ : Matrix (Fin d) (Fin d) L)) r s) ≤ 1) := by
  classical
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d × Fin d))
    (fun p => v ((H : Matrix (Fin d) (Fin d) L) p.1 p.2)) Finset.univ_nonempty
  let a := (H : Matrix (Fin d) (Fin d) L) i j
  have ha : a ≠ 0 := by
    intro hz
    apply H.ne_zero
    apply Matrix.ext
    intro r s
    have h := hmax (r, s) (Finset.mem_univ _)
    change v ((H : Matrix (Fin d) (Fin d) L) r s) ≤ v a at h
    rw [hz, map_zero, le_zero_iff] at h
    exact (Valuation.zero_iff v).mp h
  let X := a⁻¹ • (H : Matrix (Fin d) (Fin d) L)
  let Y := a • (↑H⁻¹ : Matrix (Fin d) (Fin d) L)
  have hX (r s) : X r s ∈ v.valuationSubring := by
    change v (a⁻¹ * (H : Matrix (Fin d) (Fin d) L) r s) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_one₀ (pos_iff_ne_zero.mpr
      (fun hv => ha ((Valuation.zero_iff v).mp hv)))]
    exact hmax (r, s) (Finset.mem_univ _)
  have hY (r s) : Y r s ∈ v.valuationSubring := by
    have hconj : (Y * Matrix.single s i (1 : L) * X : Matrix (Fin d) (Fin d) L) =
        (↑H⁻¹ : Matrix (Fin d) (Fin d) L) * Matrix.single s i (1 : L) *
          (H : Matrix (Fin d) (Fin d) L) := by
      rw [show Y = a • (↑H⁻¹ : Matrix (Fin d) (Fin d) L) from rfl,
        show X = a⁻¹ • (H : Matrix (Fin d) (Fin d) L) from rfl,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have hentry : (Y * Matrix.single s i (1 : L) * X : Matrix (Fin d) (Fin d) L) r j = Y r s := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single s]
      · rw [Matrix.single_mul_apply_same]
        change Y r s * (1 * (a⁻¹ * a)) = Y r s
        rw [inv_mul_cancel₀ ha, one_mul, mul_one]
      · intro t _ ht
        rw [Matrix.single_mul_apply_of_ne 1 s i t j ht X, mul_zero]
      · simp
    change v (Y r s) ≤ 1
    rw [← hentry, hconj]
    exact hint s i r j
  exact ⟨a, ha, hX, hY⟩

end Langlands.CentralSimple.UnitaryMatrixOrder
