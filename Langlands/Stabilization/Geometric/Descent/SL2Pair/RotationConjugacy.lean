import Langlands.Stabilization.Geometric.Descent.SL2Pair.Jordan
import Mathlib.NumberTheory.SumTwoSquares

/-! # Rational conjugacy to a quarter turn for integral matrices -/

noncomputable section

open scoped MatrixGroups
open Matrix SpecialLinearGroup

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

section Field

variable {K : Type*} [Field K]

/-- A determinant-one matrix with first row `(r,s)` intertwining the
quarter turn with a trace-zero matrix whose first row is `(a,b)`. -/
def rotationConjugator (a b r s : K) (hb : b ≠ 0) (he : b = r ^ 2 + s ^ 2) : SL(2, K) :=
  ⟨!![r, s; (-s - a * r) / b, (r - a * s) / b], by
    simp [Matrix.det_fin_two]
    field_simp
    linear_combination -he⟩

theorem rotationConjugator_mul (x : SL(2, K)) (ht : x.1 1 1 = -x.1 0 0)
    (hb : x.1 0 1 ≠ 0) (r s : K) (he : x.1 0 1 = r ^ 2 + s ^ 2) :
    rotationConjugator (x.1 0 0) (x.1 0 1) r s hb he * rotation K =
      x * rotationConjugator (x.1 0 0) (x.1 0 1) r s hb he := by
  have hd := x.property
  rw [det_fin_two, ht] at hd
  apply Subtype.ext
  rw [coe_mul, coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, rotationConjugator, Matrix.mul_apply, Fin.sum_univ_two, ht] <;> field_simp
  · ring
  · ring
  · linear_combination r * hd
  · linear_combination s * hd

theorem isConj_rotation_of_sq_add_sq (x : SL(2, K)) (ht : x.1 1 1 = -x.1 0 0)
    (hb : x.1 0 1 ≠ 0) (r s : K) (he : x.1 0 1 = r ^ 2 + s ^ 2) :
    IsConj (rotation K) x :=
  isConj_iff.mpr ⟨_, mul_inv_eq_iff_eq_mul.mpr (rotationConjugator_mul x ht hb r s he)⟩

theorem rotation_entries_of_isConj {x : SL(2, K)} (h : IsConj (rotation K) x) :
    x.1 1 1 = -x.1 0 0 ∧ ∃ r s : K, x.1 0 1 = r ^ 2 + s ^ 2 := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  rw [coe_mul, coe_mul, coe_inv]
  refine ⟨?_, g.1 0 0, g.1 0 1, ?_⟩ <;>
    simp [rotation, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

end Field

private theorem integer_sq_add_sq (a b c : ℤ) (hb : 0 ≤ b) (hd : a * -a - b * c = 1) :
    ∃ r s : ℚ, (b : ℚ) = r ^ 2 + s ^ 2 := by
  have hmod : IsSquare (-1 : ZMod b.toNat) := by
    have hzero : (b : ZMod b.toNat) = 0 := by
      have h := ZMod.natCast_self b.toNat
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hb] at h
      exact h
    refine ⟨(a : ZMod b.toNat), ?_⟩
    have h := congrArg (Int.castRingHom (ZMod b.toNat)) hd
    simp only [map_sub, map_mul, map_neg, map_one, Int.coe_castRingHom, hzero, zero_mul,
      sub_zero, mul_neg] at h
    exact (neg_eq_iff_eq_neg.mp h).symm
  obtain ⟨r, s, he⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one hmod
  refine ⟨r, s, ?_⟩
  have h : b = (r : ℤ) ^ 2 + (s : ℤ) ^ 2 := by
    conv_lhs => rw [← Int.toNat_of_nonneg hb]
    exact_mod_cast he
  exact_mod_cast h

/-- A rational matrix integral at all finite places in the given basis,
with real conjugacy to the quarter turn, is rationally conjugate to it. -/
theorem isConj_rotation_of_integral (x : SL(2, ℚ))
    (hi : ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.map (Int.cast : ℤ → ℚ) = x.1)
    (h : IsConj (rotation ℝ) (SpecialLinearGroup.map (algebraMap ℚ ℝ) x)) :
    IsConj (rotation ℚ) x := by
  obtain ⟨ht, r, s, he⟩ := rotation_entries_of_isConj h
  change algebraMap ℚ ℝ (x.1 1 1) = -algebraMap ℚ ℝ (x.1 0 0) at ht
  change algebraMap ℚ ℝ (x.1 0 1) = r ^ 2 + s ^ 2 at he
  have ht' : x.1 1 1 = -x.1 0 0 := (algebraMap ℚ ℝ).injective (ht.trans (map_neg _ _).symm)
  have hp : 0 ≤ x.1 0 1 := by
    have hp : 0 ≤ (x.1 0 1 : ℝ) := by
      change 0 ≤ algebraMap ℚ ℝ (x.1 0 1)
      rw [he]
      exact add_nonneg (sq_nonneg r) (sq_nonneg s)
    exact_mod_cast hp
  have hd := x.property
  rw [det_fin_two, ht'] at hd
  have hb : x.1 0 1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hd
    nlinarith [sq_nonneg (x.1 0 0)]
  obtain ⟨A, hA⟩ := hi
  have ha (i j) : x.1 i j = (A i j : ℚ) := congrArg (fun B => B i j) hA.symm
  rw [ha] at hp
  rw [ha 0 0, ha 0 1, ha 1 0] at hd
  obtain ⟨u, v, huv⟩ := integer_sq_add_sq (A 0 0) (A 0 1) (A 1 0)
    (by exact_mod_cast hp) (by exact_mod_cast hd)
  exact isConj_rotation_of_sq_add_sq x ht' hb u v ((ha 0 1).trans huv)

end Langlands.Stabilization.Geometric.Descent.SL2Pair
