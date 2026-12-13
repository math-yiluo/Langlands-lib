import Langlands.Group.GL.BruhatNormalForm
import Langlands.Group.GL.TorusConjugateIntegralGeneration
import Langlands.Group.GL.IntegralReduction

/-! # Opposite Bruhat decomposition after reduction -/

noncomputable section

namespace Langlands.GeneralLinear.IntegralReduction

open Iwasawa TorusConjugateIntegral Conductor IsLocalRing

variable {F : Type*} [Field F]

theorem exists_upper_perm_lower {n : ℕ} (a : GeneralLinear n F) :
    ∃ u ∈ upperUnipotent n F, ∃ w : Equiv.Perm (Fin n), ∃ l : GeneralLinear n F,
      (∀ i j, i < j → l i j = 0) ∧ a = u * permutation n F w * l := by
  let W := weylLong n F
  obtain ⟨u, hu, _, ⟨w, d, rfl⟩, y, hy, _, ha⟩ := BruhatNormalForm.exists_normalForm (a * W)
  let σ := w * Fin.revPerm
  let S := permutation n F σ
  have hS : S = permutation n F w * W := map_mul _ _ _
  have hd : S⁻¹ * diagonalUnits d * S = diagonalUnits (fun i => d (σ i)) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have he := permutation_conjugate_entry n F σ⁻¹ (diagonalUnits d) i j
    rw [map_inv, inv_inv, inv_inv] at he
    rw [he]
    by_cases h : i = j <;> simp [h]
  refine ⟨u, hu, σ, (S⁻¹ * diagonalUnits d * S) * (W * y * W), ?_, ?_⟩
  · intro i j hij
    rw [hd, Matrix.GeneralLinearGroup.coe_mul, diagonalUnits_val, Matrix.diagonal_mul]
    dsimp only [W]
    rw [weylLong_conjugate_entry, ((mem_upperUnipotent_iff _ _ _).mp hy).1 _ _
      (Fin.rev_lt_rev.mpr hij), mul_zero]
  · change a = u * S * _
    have he : a = u * (diagonalUnits d * permutation n F w) * y * W := by
      rw [← ha, mul_assoc, show W * W = 1 from weylLong_mul_self n F, mul_one]
    rw [he]
    simp only [mul_assoc, mul_inv_cancel_left]
    rw [hS]
    have hWW (x : GeneralLinear n F) : W * (W * x) = x := by
      rw [← mul_assoc, show W * W = 1 from weylLong_mul_self n F, one_mul]
    simp only [mul_assoc, hWW]

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) {m : ℕ}
local notation "K" => integralSubgroup (Valuation.integer v) m
local notation "k" => ResidueField (Valuation.integer v)

/-- The integral permutation representative. -/
def integralPerm (w : Equiv.Perm (Fin (m+1))) : K :=
  ⟨permutation (m+1) F w, permutation_mem_integralSubgroup w⟩

@[simp] theorem reduction_integralPerm (w : Equiv.Perm (Fin (m+1))) :
    reduction v.integer m (integralPerm v w) = permutation (m+1) k w := by
  have he : integralPerm v w = lift v.integer m (permutation (m+1) k w) := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change permutation (m+1) F w i j = _
    rw [lift_apply, permutation_entry, permutation_entry]
    split <;> simp
  rw [he, reduction_lift]

/-- Each residue class is represented by an integral upper unipotent, a permutation
and an integral lower triangular matrix, in that order. -/
theorem exists_reduction_upper_perm_lower (a : K) :
    ∃ u : K, u.val ∈ upperUnipotent (m+1) F ∧ ∃ w : Equiv.Perm (Fin (m+1)), ∃ l : K,
      (∀ i j, i < j → l.val i j = 0) ∧
      reduction v.integer m a = reduction v.integer m (u * integralPerm v w * l) := by
  obtain ⟨u, hu, w, l, hl, ha⟩ := exists_upper_perm_lower (reduction v.integer m a)
  refine ⟨lift v.integer m u, ?_, w, lift v.integer m l, ?_, ?_⟩
  · rw [mem_upperUnipotent_iff] at hu ⊢
    exact ⟨fun i j h => by simp [hu.1 i j h], fun i => by simp [hu.2 i]⟩
  · intro i j h
    simp [hl i j h]
  · simp [ha]

end Langlands.GeneralLinear.IntegralReduction
