import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.ParityMatrix
import Mathlib.Algebra.Polynomial.Roots

/-! # The invariant form on the symmetric powers of the Arthur plane -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.GlobalGL
open Polynomial Matrix

/-- The coefficients of the pure power `(p e₀ + q e₁)^(n-1)` in the monomial basis
`e₀^(n-1-j) e₁^j` of `arthurEntry`. -/
def purePower (n : ℕ+) (p q : ℂ) : Fin n → ℂ :=
  fun i => (((n : ℕ) - 1).choose i : ℂ) * p ^ ((n : ℕ) - 1 - i) * q ^ (i : ℕ)

theorem coeff_linear_pow (a b : ℂ) (N i : ℕ) :
    ((C a + C b * X) ^ N).coeff i = (N.choose i : ℂ) * a ^ (N - i) * b ^ i := by
  rw [add_comm, add_pow, finsetSum_coeff]
  have h (m : ℕ) : (C b * X) ^ m * C a ^ (N - m) * (N.choose m : ℂ[X]) =
      C (b ^ m * a ^ (N - m) * (N.choose m : ℂ)) * X ^ m := by
    rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, C_mul, C_mul]
    ring
  simp_rw [h, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hi
  · ring
  · rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- `Sym^(n-1)` of `b` sends the pure power of `v` to the pure power of `b v`. -/
theorem mulVec_purePower (n : ℕ+) (b : SL₂) (p q : ℂ) :
    (arthurHom n b).val *ᵥ purePower n p q =
      purePower n (b.val 0 0 * p + b.val 0 1 * q) (b.val 1 0 * p + b.val 1 1 * q) := by
  funext i
  have hn : (n : ℕ) = (n : ℕ) - 1 + 1 := by have := n.pos; omega
  have hlin : C p * (C (b.val 0 0) + C (b.val 1 0) * X) + C q * (C (b.val 0 1) + C (b.val 1 1) * X) =
      C (b.val 0 0 * p + b.val 0 1 * q) + C (b.val 1 0 * p + b.val 1 1 * q) * X := by
    simp only [C_add, C_mul]
    ring
  have key := coeff_linear_pow (b.val 0 0 * p + b.val 0 1 * q) (b.val 1 0 * p + b.val 1 1 * q)
    ((n : ℕ) - 1) i
  rw [← hlin, add_comm, add_pow, finsetSum_coeff, ← hn, ← Fin.sum_univ_eq_sum_range] at key
  rw [purePower, ← key]
  simp only [mulVec, dotProduct, arthurHom_apply, arthurEntry, purePower]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : (C q * (C (b.val 0 1) + C (b.val 1 1) * X)) ^ (j : ℕ) *
      (C p * (C (b.val 0 0) + C (b.val 1 0) * X)) ^ ((n : ℕ) - 1 - j) *
        ((((n : ℕ) - 1).choose j : ℕ) : ℂ[X]) =
      C ((((n : ℕ) - 1).choose j : ℂ) * p ^ ((n : ℕ) - 1 - j) * q ^ (j : ℕ)) *
        ((C (b.val 0 0) + C (b.val 1 0) * X) ^ ((n : ℕ) - 1 - j) *
          (C (b.val 0 1) + C (b.val 1 1) * X) ^ (j : ℕ)) := by
    rw [mul_pow, mul_pow, ← C_eq_natCast, C_mul, C_mul, C_pow, C_pow]
    ring
  rw [h, coeff_C_mul, mul_comm]

/-- The Gram matrix of the invariant form, antidiagonal with entries `(-1)^i / binom(n-1,i)`. -/
def arthurGram (n : ℕ+) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j = i.rev then (-1 : ℂ) ^ (i : ℕ) / (((n : ℕ) - 1).choose i : ℂ) else 0

/-- The inverse of `arthurGram`. -/
def arthurGramInv (n : ℕ+) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if j = i.rev then (-1 : ℂ) ^ (j : ℕ) * (((n : ℕ) - 1).choose j : ℂ) else 0

theorem choose_ne_zero (n : ℕ+) (i : Fin n) : (((n : ℕ) - 1).choose i : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_sub_one_of_lt i.isLt)).ne'

theorem arthurGram_mulVec (n : ℕ+) (v : Fin n → ℂ) (i : Fin n) :
    (arthurGram n *ᵥ v) i = (-1 : ℂ) ^ (i : ℕ) / (((n : ℕ) - 1).choose i : ℂ) * v i.rev := by
  simp only [mulVec, dotProduct, arthurGram, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- The form evaluated on two pure powers is the `(n-1)`-st power of their determinant. -/
theorem purePower_gram (n : ℕ+) (p q p' q' : ℂ) :
    purePower n p q ⬝ᵥ (arthurGram n *ᵥ purePower n p' q') =
      (p * q' - q * p') ^ ((n : ℕ) - 1) := by
  have hn : (n : ℕ) = (n : ℕ) - 1 + 1 := by have := n.pos; omega
  rw [sub_eq_neg_add, add_pow, ← hn, ← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, arthurGram_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ (n : ℕ) - 1 := Nat.le_sub_one_of_lt i.isLt
  have hrev : (i.rev : ℕ) = (n : ℕ) - 1 - i := by rw [Fin.val_rev]; omega
  simp only [purePower, hrev, Nat.sub_sub_self hi, Nat.choose_symm hi]
  have hc := choose_ne_zero n i
  rw [neg_pow]
  field_simp
  ring

/-- A vector orthogonal to every pure power `(e₀ + t e₁)^(n-1)` vanishes. -/
theorem eq_zero_of_purePower (n : ℕ+) (w : Fin n → ℂ)
    (h : ∀ t : ℂ, purePower n 1 t ⬝ᵥ w = 0) : w = 0 := by
  let P : ℂ[X] := ∑ j : Fin n, C ((((n : ℕ) - 1).choose j : ℂ) * w j) * X ^ (j : ℕ)
  have hP : P = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero, ← h t]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, dotProduct, purePower,
      one_pow, mul_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  funext i
  have hi := congrArg (fun f : ℂ[X] => f.coeff i) hP
  simp only [P, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, Fin.val_inj,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hi
  exact (mul_eq_zero.mp hi).resolve_left (choose_ne_zero n i)

/-- **Invariance.** `Sym^(n-1)` preserves the form with Gram matrix `arthurGram`. -/
theorem arthurGram_invariant (n : ℕ+) (b : SL₂) :
    ((arthurHom n b).val)ᵀ * arthurGram n * (arthurHom n b).val = arthurGram n := by
  set M := (arthurHom n b).val with hM
  have hdet : b.val 0 0 * b.val 1 1 - b.val 0 1 * b.val 1 0 = 1 := by
    have := b.prop
    rwa [Matrix.det_fin_two] at this
  set K := Mᵀ * arthurGram n * M - arthurGram n with hK
  have key : ∀ s t : ℂ, purePower n 1 s ⬝ᵥ (K *ᵥ purePower n 1 t) = 0 := by
    intro s t
    rw [hK, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, hM, mulVec_purePower, mulVec_purePower, purePower_gram, purePower_gram,
      sub_eq_zero]
    congr 1
    linear_combination (t - s) * hdet
  have h1 : ∀ t, K *ᵥ purePower n 1 t = 0 := fun t =>
    eq_zero_of_purePower n _ (fun s => key s t)
  have h2 : K = 0 := by
    ext i j
    have := eq_zero_of_purePower n (fun j => K i j) (fun t => by
      rw [dotProduct_comm]
      exact congrFun (h1 t) i)
    exact congrFun this j
  exact sub_eq_zero.mp h2

theorem neg_one_pow_rev (n : ℕ+) (i : Fin n) :
    (-1 : ℂ) ^ (i.rev : ℕ) = (-1 : ℂ) ^ ((n : ℕ) - 1) * (-1) ^ (i : ℕ) := by
  have hi : (i : ℕ) ≤ (n : ℕ) - 1 := Nat.le_sub_one_of_lt i.isLt
  have hrev : (i.rev : ℕ) = (n : ℕ) - 1 - i := by rw [Fin.val_rev]; omega
  rw [hrev]
  conv_rhs => rw [← Nat.sub_add_cancel hi, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **Parity.** The form is symmetric for odd `n` and alternating for even `n`. -/
theorem arthurGram_transpose (n : ℕ+) :
    (arthurGram n)ᵀ = (-1 : ℂ) ^ ((n : ℕ) - 1) • arthurGram n := by
  ext i j
  simp only [transpose_apply, Matrix.smul_apply, smul_eq_mul, arthurGram]
  by_cases hj : j = i.rev
  · subst hj
    have hi : (i : ℕ) ≤ (n : ℕ) - 1 := Nat.le_sub_one_of_lt i.isLt
    have hrev : (i.rev : ℕ) = (n : ℕ) - 1 - i := by rw [Fin.val_rev]; omega
    rw [ite_eq_left (Fin.rev_rev i).symm, ite_eq_left rfl, neg_one_pow_rev, hrev,
      Nat.choose_symm hi]
    ring
  · have hj' : ¬ i = j.rev := fun h => hj (by rw [h, Fin.rev_rev])
    rw [ite_eq_right hj, ite_eq_right hj', mul_zero]

theorem arthurGram_mul_inv (n : ℕ+) : arthurGram n * arthurGramInv n = 1 := by
  ext i k
  simp only [mul_apply, arthurGram, arthurGramInv, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Fin.rev_rev, one_apply]
  by_cases hk : k = i
  · subst hk
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hc := choose_ne_zero n k
    field_simp
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), mul_zero]

/-- The Gram matrix as an invertible matrix. -/
def arthurGramUnits (n : ℕ+) : GL (Fin n) ℂ :=
  ⟨arthurGram n, arthurGramInv n, arthurGram_mul_inv n, mul_eq_one_comm.mp (arthurGram_mul_inv n)⟩

theorem arthurHom_hasMatrixParity (n : ℕ+) :
    HasMatrixParity (ConjugationData.untwisted SL₂) (arthurHom n) ((-1 : ℂ) ^ ((n : ℕ) - 1)) := by
  refine ⟨neg_one_pow_eq_or ℂ _, arthurGramUnits n, fun g => ?_, ?_⟩
  · exact arthurGram_invariant n g
  · change (arthurGram n)ᵀ = _ • (arthurGram n * (arthurHom n 1).val)
    rw [map_one, Units.val_one, Matrix.mul_one]
    exact arthurGram_transpose n

/-- **`S_n` has parity `(-1)^(n-1)`**: orthogonal for odd `n`, symplectic for even `n`. -/
theorem arthurHom_hasParity (n : ℕ+) :
    HasParity (ConjugationData.untwisted SL₂) (arthurHom n) ((-1 : ℂ) ^ ((n : ℕ) - 1)) :=
  (parityMatrix SL₂ (ConjugationData.untwisted SL₂) n (arthurHom n) _).mpr
    (arthurHom_hasMatrixParity n)

end Langlands.Endoscopy.Parameter.GlobalGL
