import Langlands.Representation.RankinSelberg.FiniteCauchyBinet
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-! # Principal minors of a triangular product `A · diag(d) · B`

Let `F` be a field with a valuation `v` with values in `ℤᵐ⁰`, let `A, B` be integral `n × n`
matrices and `d` a diagonal with `v(d_i) = exp(-μ_i)`. Suppose `X = A · diag(d) · B` is upper
triangular with `v(X_{ii}) = exp(-λ_i)`. A lower bound for all sums of `j` distinct entries of `μ`
also bounds all sums of `j` distinct entries of `λ` (`sum_emb_ge_of_triangular`).
If moreover `A` and `B` have integral inverses, the total sums agree (`sum_eq_of_triangular`).

The proof bounds each principal `j × j` minor of `X` by Cauchy–Binet
(`GeneralLinear.Spherical.det_rectangular_mul_eq_sum_embeddings`). Each term contains the
product of `j` distinct values `d_i`. For decreasing `μ`, the sum of its last `j` entries gives
a lower bound on the corresponding sum of exponents (`suffixSum_le_sum_emb`).
-/

noncomputable section

open scoped WithZero

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

section Suffix

variable {n : ℕ}

/-- The sum of the values of `f` at the last `j` positions. -/
def suffixSum (f : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => n - j ≤ (i : ℕ)), f i

/-- The last `j` positions, in increasing order. -/
def lastEmb (j : ℕ) (hj : j ≤ n) : Fin j ↪ Fin n where
  toFun i := ⟨n - j + i, by omega⟩
  inj' a b h := by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)

theorem lastEmb_apply (j : ℕ) (hj : j ≤ n) (i : Fin j) :
    ((lastEmb j hj i : Fin n) : ℕ) = n - j + i := rfl

theorem map_lastEmb (j : ℕ) (hj : j ≤ n) :
    Finset.univ.map (lastEmb j hj) = Finset.univ.filter (fun i : Fin n => n - j ≤ (i : ℕ)) := by
  ext i
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨a, rfl⟩
    rw [lastEmb_apply]
    omega
  · intro h
    refine ⟨⟨i - (n - j), by omega⟩, Fin.ext ?_⟩
    rw [lastEmb_apply]
    simp only
    omega

theorem sum_lastEmb (f : Fin n → ℤ) (j : ℕ) (hj : j ≤ n) :
    ∑ i : Fin j, f (lastEmb j hj i) = suffixSum f j := by
  rw [suffixSum, ← map_lastEmb j hj, Finset.sum_map]

theorem suffixSum_self (f : Fin n → ℤ) : suffixSum f n = ∑ i, f i := by
  unfold suffixSum
  congr 1
  ext i
  simp

/-- The sum of `j` distinct values of a decreasing function is at least the sum of its last `j`
values. -/
theorem suffixSum_le_sum_emb {μ : Fin n → ℤ} (hμ : Antitone μ) {j : ℕ} (f : Fin j ↪ Fin n) :
    suffixSum μ j ≤ ∑ i, μ (f i) := by
  classical
  have hj : j ≤ n := by simpa using Fintype.card_le_of_embedding f
  set S := Finset.univ.map f
  set T := Finset.univ.filter (fun i : Fin n => n - j ≤ (i : ℕ))
  have hS : ∑ i, μ (f i) = ∑ s ∈ S, μ s := by rw [Finset.sum_map]
  have hcS : S.card = j := by simp [S]
  have hcT : T.card = j := by
    change (Finset.univ.filter (fun i : Fin n => n - j ≤ (i : ℕ))).card = j
    rw [← map_lastEmb j hj, Finset.card_map]
    simp
  rw [hS, suffixSum]
  change ∑ t ∈ T, μ t ≤ ∑ s ∈ S, μ s
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · have hT0 : T = ∅ := Finset.card_eq_zero.mp (hcT.trans h0)
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (hcS.trans h0)
    rw [hT0, hS0]
  set c := μ ⟨n - j, by omega⟩
  have hcard : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hST : ∑ s ∈ S \ T, c ≤ ∑ s ∈ S \ T, μ s := by
    apply Finset.sum_le_sum
    intro s hs
    have hs' : s ∉ T := (Finset.mem_sdiff.mp hs).2
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hs'
    exact hμ (show s ≤ (⟨n - j, by omega⟩ : Fin n) from Fin.le_iff_val_le_val.mpr (by simp; omega))
  have hTS : ∑ t ∈ T \ S, μ t ≤ ∑ t ∈ T \ S, c := by
    apply Finset.sum_le_sum
    intro t ht
    have ht' : t ∈ T := (Finset.mem_sdiff.mp ht).1
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht'
    exact hμ (show (⟨n - j, by omega⟩ : Fin n) ≤ t from Fin.le_iff_val_le_val.mpr (by simpa using ht'))
  rw [Finset.sum_const, hcard] at hST
  rw [Finset.sum_const] at hTS
  have eS : ∑ s ∈ S, μ s = ∑ s ∈ S \ T, μ s + ∑ s ∈ S ∩ T, μ s := by
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S), Finset.sdiff_inter_self_left]
  have eT : ∑ t ∈ T, μ t = ∑ t ∈ T \ S, μ t + ∑ t ∈ S ∩ T, μ t := by
    rw [Finset.inter_comm, ← Finset.sum_sdiff (Finset.inter_subset_left : T ∩ S ⊆ T),
      Finset.sdiff_inter_self_left]
  rw [eS, eT]
  linarith

end Suffix

section Valuation

variable {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)

theorem exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    WithZero.exp (∑ i ∈ s, f i) = ∏ i ∈ s, WithZero.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, WithZero.exp_add, ih]

/-- The determinant of an integral matrix is integral. -/
theorem val_det_le_one {m : Type*} [Fintype m] [DecidableEq m] (M : Matrix m m F)
    (hM : ∀ i j, v (M i j) ≤ 1) : v M.det ≤ 1 := by
  let M' : Matrix m m v.integer := fun i j => ⟨M i j, hM i j⟩
  have hmap : v.integer.subtype.mapMatrix M' = M := by
    ext i j
    rfl
  have h := RingHom.map_det v.integer.subtype M'
  rw [hmap] at h
  rw [← h]
  exact (M'.det).2

variable {n : ℕ}

/-- A lower bound on the sums of `j` distinct diagonal exponents of the diagonal factor
also bounds the exponents on every principal `j`-minor of a triangular product. -/
theorem sum_emb_ge_of_triangular {A B : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i j, v (A i j) ≤ 1) (hB : ∀ i j, v (B i j) ≤ 1) {d : Fin n → F}
    {μ l : Fin n → ℤ} (hd : ∀ i, v (d i) = WithZero.exp (-μ i))
    (hX : (A * Matrix.diagonal d * B).BlockTriangular id)
    (hl : ∀ i, v ((A * Matrix.diagonal d * B) i i) = WithZero.exp (-l i))
    {j : ℕ} (e : Fin j ↪o Fin n) (b : ℤ) (hb : ∀ f : Fin j ↪ Fin n, b ≤ ∑ a, μ (f a)) :
    b ≤ ∑ a, l (e a) := by
  classical
  set X := A * Matrix.diagonal d * B
  have hsub : X.submatrix e e =
      (A.submatrix e id * Matrix.diagonal d) * B.submatrix id e := by
    apply Matrix.ext
    intro a b
    simp only [X, Matrix.submatrix_apply, Matrix.mul_apply, id]
  have htri : (X.submatrix e e).BlockTriangular id := by
    intro a b hab
    simp only [Matrix.submatrix_apply]
    apply hX
    exact e.strictMono hab
  have hval : v (X.submatrix e e).det = WithZero.exp (-∑ a, l (e a)) := by
    rw [Matrix.det_of_isUpperTriangular htri, map_prod, ← Finset.sum_neg_distrib, exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [Matrix.submatrix_apply]
    exact hl (e a)
  have hbound : v (X.submatrix e e).det ≤ WithZero.exp (-b) := by
    rw [hsub, GeneralLinear.Spherical.det_rectangular_mul_eq_sum_embeddings]
    apply v.map_sum_le
    intro f _
    rw [map_mul]
    have h1 : v (∏ a, (A.submatrix e id * Matrix.diagonal d) a (f a)) ≤
        WithZero.exp (-b) := by
      rw [map_prod]
      calc ∏ a, v ((A.submatrix e id * Matrix.diagonal d) a (f a))
          ≤ ∏ a, WithZero.exp (-μ (f a)) := by
            apply Finset.prod_le_prod
            intro a _
            rw [Matrix.mul_diagonal, Matrix.submatrix_apply, map_mul, ← hd]
            exact mul_le_of_le_one_left' (hA _ _)
        _ = WithZero.exp (-∑ a, μ (f a)) := by
            rw [← Finset.sum_neg_distrib, exp_sum]
        _ ≤ WithZero.exp (-b) := by
            rw [WithZero.exp_le_exp]
            exact neg_le_neg (hb f)
    have h2 : v ((B.submatrix id e).submatrix f id).det ≤ 1 :=
      val_det_le_one v _ fun a b => hB _ _
    calc v (∏ a, (A.submatrix e id * Matrix.diagonal d) a (f a)) *
          v ((B.submatrix id e).submatrix f id).det
        ≤ WithZero.exp (-b) * 1 := mul_le_mul' h1 h2
      _ = _ := mul_one _
  rw [hval, WithZero.exp_le_exp] at hbound
  linarith

/-- **Equal totals.** If `A` and `B` also have integral inverses, the determinant gives
`∑ λ = ∑ μ`. -/
theorem sum_eq_of_triangular {A A' B B' : Matrix (Fin n) (Fin n) F}
    (hA : ∀ i j, v (A i j) ≤ 1) (hA' : ∀ i j, v (A' i j) ≤ 1) (hAA : A * A' = 1)
    (hB : ∀ i j, v (B i j) ≤ 1) (hB' : ∀ i j, v (B' i j) ≤ 1) (hBB : B * B' = 1)
    {d : Fin n → F} {μ l : Fin n → ℤ} (hd : ∀ i, v (d i) = WithZero.exp (-μ i))
    (hX : (A * Matrix.diagonal d * B).BlockTriangular id)
    (hl : ∀ i, v ((A * Matrix.diagonal d * B) i i) = WithZero.exp (-l i)) :
    ∑ i, μ i = ∑ i, l i := by
  have unit_det : ∀ {M M' : Matrix (Fin n) (Fin n) F}, (∀ i j, v (M i j) ≤ 1) →
      (∀ i j, v (M' i j) ≤ 1) → M * M' = 1 → v M.det = 1 := by
    intro M M' hM hM' hMM
    have h := congrArg (fun N => v N.det) hMM
    simp only [Matrix.det_mul, map_mul, Matrix.det_one, map_one] at h
    have h1 := val_det_le_one v M hM
    have h2 := val_det_le_one v M' hM'
    refine le_antisymm h1 ?_
    calc (1 : ℤᵐ⁰) = v M.det * v M'.det := h.symm
      _ ≤ v M.det * 1 := mul_le_mul_right h2 _
      _ = v M.det := mul_one _
  have hdet := congrArg v (Matrix.det_of_isUpperTriangular hX)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul,
    unit_det hA hA' hAA, unit_det hB hB' hBB, one_mul, mul_one, map_prod, map_prod] at hdet
  simp only [hd, hl] at hdet
  rw [← exp_sum, ← exp_sum, Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hdet
  have := WithZero.exp_injective hdet
  linarith

end Valuation

end Langlands.Shimura.SatakeAlgebra
