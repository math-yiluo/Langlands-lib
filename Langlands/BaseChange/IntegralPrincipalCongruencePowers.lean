import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.CyclicInductionIwahoriContraction

/-! # Powers in principal congruence subgroups -/

noncomputable section

namespace Langlands.BaseChange

open Filter Matrix Langlands.Conductor Langlands.Unramified

open private one_add_pow_of_mul_eq_zero from Langlands.BaseChange.CyclicInductionIwahoriContraction

/-- If `p` belongs to the ideal, taking `p`-th powers raises the positive
principal congruence level by one. -/
theorem integralPrincipalCongruence_pow_succ {R : Type*} [CommRing R] {r : ℕ}
    (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I) (k : ℕ) (hk : 0 < k)
    (g : GeneralLinear (r + 1) R) (hg : g ∈ integralPrincipalCongruence r (I ^ k)) :
    g ^ p ∈ integralPrincipalCongruence r (I ^ (k + 1)) := by
  let q := Ideal.Quotient.mk (I ^ (k + 1))
  let f : Matrix (Fin (r + 1)) (Fin (r + 1)) R →+*
      Matrix (Fin (r + 1)) (Fin (r + 1)) (R ⧸ (I ^ (k + 1))) := q.mapMatrix
  let X := g.val - 1
  let Y := f X
  have hX (i j : Fin (r + 1)) : X i j ∈ I ^ k :=
    (mem_integralPrincipalCongruence r (I ^ k) g).mp hg i j
  have hXY (i j : Fin (r + 1)) : (X * X) i j ∈ I ^ (k + 1) := by
    rw [Matrix.mul_apply]
    apply Ideal.sum_mem
    intro l _
    apply Ideal.pow_le_pow_right (I := I) (show k + 1 ≤ k + k by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul (hX i l) (hX l j)
  have hY : Y * Y = 0 := by
    change f X * f X = 0
    rw [← map_mul]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hXY i j)
  have hpY : p • Y = 0 := by
    ext i j
    change (p • Y) i j = 0
    rw [Matrix.smul_apply]
    change p • q (X i j) = 0
    rw [← map_nsmul q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [nsmul_eq_mul, pow_succ]
    exact Ideal.mul_mem_mul_rev (hX i j) hp
  have hgY : f g.val = 1 + Y := by
    change f g.val = 1 + f (g.val - 1)
    rw [map_sub, map_one]
    abel
  have hpow : f (g ^ p).val = 1 := by
    change f (g.val ^ p) = 1
    rw [map_pow, hgY, one_add_pow_of_mul_eq_zero hY, hpY, add_zero]
  apply (mem_integralPrincipalCongruence r (I ^ (k + 1)) (g ^ p)).mpr
  intro i j
  have hzero : f ((g ^ p).val - 1) = 0 := by rw [map_sub, hpow, map_one, sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun M => M i j) hzero)

end Langlands.BaseChange
