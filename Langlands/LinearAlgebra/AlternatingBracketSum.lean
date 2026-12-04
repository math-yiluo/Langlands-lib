import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Rearranging the bracket sum of a Chevalley–Eilenberg type differential

For an alternating map `f` of `q + 1` arguments, a tuple `x` of length `q + 2` and a family
`B a b` of vectors indexed by pairs of positions, the sum
`∑_j ∑_{i < j} (-1)^j f(x₀, …, x_{i-1}, B_{i j}, x_{i+1}, …, x̂_j, …)` equals minus the sum
`∑_{i ≤ j} (-1)^(i + j) f(B_{i, j+1}, x₀, …, x̂_i, …, x̂_{j+1}, …)` written with the positions
`(i, j + 1)` used in Mathlib's formulas for the exterior derivative and for alternatization.
-/

set_option autoImplicit false

namespace Langlands

open Finset

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Moving the bracket from position `i` to the front and reindexing the pairs `i < j` by
`(i, j + 1)` with `i ≤ j`. -/
theorem sum_update_removeNth_eq_neg_sum_vecCons {q : ℕ} (f : M [⋀^Fin (q + 1)]→ₗ[R] N)
    (B : Fin (q + 2) → Fin (q + 2) → M) (x : Fin (q + 2) → M) :
    ∑ j : Fin (q + 2), ∑ i ∈ univ.filter (fun i : Fin (q + 1) => (i : ℕ) < j),
        ((-1 : ℤ) ^ (j : ℕ)) • f (Function.update (Fin.removeNth j x) i (B i.castSucc j)) =
      -∑ i : Fin (q + 1), ∑ j ∈ Ici i, ((-1 : ℤ) ^ (i + j : ℕ)) •
        f (Matrix.vecCons (B i.castSucc j.succ) (j.removeNth (i.castSucc.removeNth x))) := by
  rw [Fin.sum_univ_succ]
  have h0 : ∑ i ∈ univ.filter (fun i : Fin (q + 1) => (i : ℕ) < ((0 : Fin (q + 2)) : ℕ)),
      ((-1 : ℤ) ^ ((0 : Fin (q + 2)) : ℕ)) •
        f (Function.update (Fin.removeNth 0 x) i (B i.castSucc 0)) = 0 := by
    apply sum_eq_zero
    intro i hi
    simp at hi
  rw [h0, zero_add]
  have hfilter (j : Fin (q + 1)) : univ.filter (fun i : Fin (q + 1) => (i : ℕ) < (j.succ : ℕ)) =
      univ.filter (fun i : Fin (q + 1) => i ≤ j) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.val_succ, Nat.lt_succ_iff, Fin.le_def]
  simp only [hfilter]
  rw [sum_comm' (t' := univ) (s' := fun j => univ.filter (fun i : Fin (q + 1) => i ≤ j))
    (t := fun i => Ici i) (s := univ) (by
      intro i j
      simp only [mem_univ, true_and, mem_filter, mem_Ici, and_true])]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hj : i ≤ j := by simpa using hi
  have hlt : i.castSucc < j.succ := Fin.castSucc_lt_succ_iff.mpr hj
  have hrem : Fin.removeNth i (Fin.removeNth j.succ x) =
      j.removeNth (i.castSucc.removeNth x) := by
    rw [Fin.removeNth_removeNth_eq_swap, Fin.succAbove_of_castSucc_lt _ _ hlt,
      Fin.predAbove_of_castSucc_lt _ _ hlt, Fin.pred_succ]
  rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth, hrem, smul_smul, Fin.val_succ,
    ← pow_add, ← neg_smul]
  congr 1
  rw [show (j : ℕ) + 1 + i = (i + j) + 1 by omega, pow_succ, mul_neg_one]

end Langlands
