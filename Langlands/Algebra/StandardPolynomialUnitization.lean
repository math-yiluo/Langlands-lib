import Langlands.MathlibBase
import Langlands.Algebra.StandardPolynomial

/-!
# The standard polynomial on the unitization of a set

For the standard polynomial `s_n` (`Langlands.Algebra.standardPolynomial`) this module proves:

* `standardPolynomial_succ`: the expansion along the first factor,
  `s_{n+1}(x) = ∑ᵢ (-1)^i x_i s_n(x_0, …, x̂_i, …, x_n)`;
* `standardPolynomial_eq_zero_of_le`: if `s_n` vanishes on all `n`-tuples from a set `N`, then
  `s_m` vanishes on all `m`-tuples from `N` for every `m ≥ n`;
* `standardPolynomial_cons_one`: `s_{m+1}(1, w) = s_m(w)` for even `m` and `0` for odd `m`;
* `standardPolynomial_add_algebraMap`: in even degree, `s_m` is unchanged when scalars are
  added to its arguments;
* `standardPolynomial_eq_zero_of_unitization`: if `s_r` vanishes on all `r`-tuples from a set `N`
  of a `k`-algebra `B`, then `s_{2j+1}` vanishes on all tuples of elements `c • 1 + y` with
  `c ∈ k` and `y ∈ N`, for every `j` with `r ≤ 2 j`.
-/

noncomputable section

open Equiv

namespace Langlands.Algebra

section Ring

variable {R : Type*} [Ring R]

/-- `s_0 = 1`. -/
theorem standardPolynomial_zero (x : Fin 0 → R) : standardPolynomial x = 1 := by
  simp [standardPolynomial]

/-- `s_1(x) = x_0`. -/
theorem standardPolynomial_one (x : Fin 1 → R) : standardPolynomial x = x 0 := by
  simp [standardPolynomial]

/-- **Expansion along the first factor.** Grouping the permutations by the index of the first
factor, `s_{n+1}(x) = ∑ᵢ (-1)^i x_i s_n(x_0, …, x̂_i, …, x_n)`. -/
theorem standardPolynomial_succ {n : ℕ} (x : Fin (n + 1) → R) :
    standardPolynomial x =
      ∑ i : Fin (n + 1), ((-1 : ℤ) ^ (i : ℕ)) • (x i * standardPolynomial (i.removeNth x)) := by
  cases n with
  | zero =>
    rw [standardPolynomial_one, Fin.sum_univ_one, standardPolynomial_zero]
    simp
  | succ n =>
    rw [standardPolynomial, ← Equiv.sum_comp Perm.decomposeFin'.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [standardPolynomial, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Perm.decomposeFin'_symm, Perm.sign_decomposeFin'Symm, List.ofFn_succ,
      Perm.decomposeFin'Symm_zero, Perm.decomposeFin'Symm_succ, List.prod_cons]
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, mul_smul,
      mul_smul_comm]
    rfl

/-- If `s_n` vanishes on all `n`-tuples from `N`, then `s_{n+1}` vanishes on all
`(n+1)`-tuples from `N`. -/
theorem standardPolynomial_succ_eq_zero {N : Set R} {n : ℕ}
    (h : ∀ y : Fin n → R, (∀ i, y i ∈ N) → standardPolynomial y = 0)
    (x : Fin (n + 1) → R) (hx : ∀ i, x i ∈ N) : standardPolynomial x = 0 := by
  rw [standardPolynomial_succ]
  exact Finset.sum_eq_zero fun i _ => by
    rw [h (i.removeNth x) (fun j => hx _), mul_zero, smul_zero]

/-- If `s_n` vanishes on all `n`-tuples from `N`, then `s_m` vanishes on all `m`-tuples from `N`
for every `m ≥ n`. -/
theorem standardPolynomial_eq_zero_of_le {N : Set R} {n m : ℕ} (hnm : n ≤ m)
    (h : ∀ y : Fin n → R, (∀ i, y i ∈ N) → standardPolynomial y = 0) :
    ∀ x : Fin m → R, (∀ i, x i ∈ N) → standardPolynomial x = 0 := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact standardPolynomial_succ_eq_zero ih

/-- Permuting the arguments multiplies `s_n` by the sign of the permutation. -/
theorem standardPolynomial_comp_perm {n : ℕ} (x : Fin n → R) (σ : Perm (Fin n)) :
    standardPolynomial (fun i => x (σ i)) =
      ((Perm.sign σ : ℤˣ) : ℤ) • standardPolynomial x := by
  unfold standardPolynomial
  rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ⁻¹)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Equiv.coe_mulLeft, Perm.sign_mul, Units.val_mul, mul_smul,
    Perm.coe_mul, Function.comp_apply, Perm.inv_def, Equiv.apply_symm_apply, Perm.sign_symm]

/-- `s_{m+1}(1, w_0, …, w_{m-1})` is `s_m(w)` for even `m` and `0` for odd `m`. -/
theorem standardPolynomial_cons_one : ∀ (m : ℕ) (w : Fin m → R),
    standardPolynomial (Fin.cons (1 : R) w : Fin (m + 1) → R) =
      if Even m then standardPolynomial w else 0
  | 0, w => by
    rw [standardPolynomial_one, standardPolynomial_zero]
    simp
  | m + 1, w => by
    have hrem : ∀ j : Fin (m + 1), Fin.removeNth j.succ (Fin.cons (1 : R) w : Fin (m + 2) → R) =
        Fin.cons (1 : R) (Fin.removeNth j w) := by
      intro j
      funext l
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [Fin.removeNth]
      · simp [Fin.removeNth]
    rw [standardPolynomial_succ, Fin.sum_univ_succ]
    simp only [hrem, standardPolynomial_cons_one m, Fin.val_zero, pow_zero, one_smul, one_mul,
      Fin.cons_zero, Fin.cons_succ, Fin.val_succ]
    have hrem0 : Fin.removeNth 0 (Fin.cons (1 : R) w : Fin (m + 2) → R) = w := by
      funext l
      simp [Fin.removeNth]
    rw [hrem0]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := Nat.even_add_one.not.mpr (not_not.mpr hm)
      simp only [hm1, hm, ↓reduceIte]
      rw [standardPolynomial_succ w, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
    · have hm1 : Even (m + 1) := Nat.even_add_one.mpr hm
      simp only [hm1, hm, ↓reduceIte, mul_zero, smul_zero, Finset.sum_const_zero, add_zero]

/-- `s_{n+2}(a, t_0, …, t̂_i, …)` (the argument `a` followed by `t` with `t_i` removed) equals
`± s_{n+2}(t)` with the `i`-th argument of `t` replaced by `a`; the sign is that of the
permutation moving `i` to the front. -/
theorem standardPolynomial_cons_removeNth {n : ℕ} (t : Fin (n + 2) → R) (i : Fin (n + 2))
    (a : R) :
    standardPolynomial (Fin.cons a (i.removeNth t) : Fin (n + 2) → R) =
      ((Perm.sign (Perm.decomposeFin'Symm i 1) : ℤˣ) : ℤ) •
        standardPolynomial (Function.update t i a) := by
  rw [← standardPolynomial_comp_perm]
  congr 1
  funext l
  refine Fin.cases ?_ (fun l => ?_) l
  · simp
  · simp only [Fin.cons_succ, Perm.decomposeFin'Symm_succ, Perm.coe_one, id_eq]
    rw [Function.update_of_ne (Fin.succAbove_ne i l)]
    rfl

/-- In even degree `n + 2`, `s_{n+2}` vanishes as soon as one argument is `1`. -/
theorem standardPolynomial_update_one {n : ℕ} (hn : Even n) (t : Fin (n + 2) → R)
    (i : Fin (n + 2)) : standardPolynomial (Function.update t i 1) = 0 := by
  have h := standardPolynomial_cons_removeNth t i (1 : R)
  have hn1 : ¬ Even (n + 1) := Nat.even_add_one.not.mpr (not_not.mpr hn)
  rw [standardPolynomial_cons_one] at h
  simp only [hn1, ↓reduceIte] at h
  have hsq : ((Perm.sign (Perm.decomposeFin'Symm i 1) : ℤˣ) : ℤ) *
      ((Perm.sign (Perm.decomposeFin'Symm i 1) : ℤˣ) : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have := congrArg (fun z : R => ((Perm.sign (Perm.decomposeFin'Symm i 1) : ℤˣ) : ℤ) • z) h
  simp only [smul_zero, smul_smul, hsq, one_smul] at this
  exact this.symm

end Ring

section Algebra

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

/-- In even degree, adding a scalar to one argument does not change `s_m`. -/
theorem standardPolynomial_update_add_algebraMap {m : ℕ} (hm : Even m) (t : Fin m → B)
    (i : Fin m) (c : k) (a : B) :
    standardPolynomial (Function.update t i (algebraMap k B c + a)) =
      standardPolynomial (Function.update t i a) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := by
    rcases m with _ | _ | n
    · exact i.elim0
    · exact absurd hm (by decide)
    · exact ⟨n, rfl⟩
  have hn : Even n := by
    rcases hm with ⟨j, hj⟩
    exact ⟨j - 1, by omega⟩
  simp only [standardPolynomial_eq_alternatization (k := k)]
  rw [AlternatingMap.map_update_add, Algebra.algebraMap_eq_smul_one, AlternatingMap.map_update_smul,
    ← standardPolynomial_eq_alternatization, standardPolynomial_update_one hn, smul_zero,
    zero_add]

/-- In even degree, `s_m(c_0 • 1 + y_0, …) = s_m(y_0, …)`. -/
theorem standardPolynomial_add_algebraMap {m : ℕ} (hm : Even m) (c : Fin m → k)
    (y : Fin m → B) :
    standardPolynomial (fun i => algebraMap k B (c i) + y i) = standardPolynomial y := by
  classical
  have key : ∀ s : Finset (Fin m),
      standardPolynomial (fun i => if i ∈ s then algebraMap k B (c i) + y i else y i) =
        standardPolynomial y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      set z : Fin m → B := fun i => if i ∈ s then algebraMap k B (c i) + y i else y i with hz
      have h1 : (fun i => if i ∈ insert j s then algebraMap k B (c i) + y i else y i) =
          Function.update z j (algebraMap k B (c j) + y j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]
          simp [hz, Finset.mem_insert, hij]
      have h2 : z = Function.update z j (y j) := by
        rw [eq_comm, Function.update_eq_self_iff]
        simp [hz, hj]
      rw [h1, standardPolynomial_update_add_algebraMap hm, ← h2, ih]
  simpa using key Finset.univ

/-- **The standard identity on the unitization.** If `s_r` vanishes on all `r`-tuples from a set
`N` of a `k`-algebra `B`, then `s_{2j+1}` vanishes on all `(2j+1)`-tuples of elements of the
form `c • 1 + y` with `c ∈ k` and `y ∈ N`, for every `j` with `r ≤ 2 j`. -/
theorem standardPolynomial_eq_zero_of_unitization {N : Set B} {r : ℕ}
    (h : ∀ y : Fin r → B, (∀ i, y i ∈ N) → standardPolynomial y = 0) {j : ℕ} (hj : r ≤ 2 * j)
    (x : Fin (2 * j + 1) → B) (hx : ∀ i, ∃ c : k, ∃ y ∈ N, x i = algebraMap k B c + y) :
    standardPolynomial x = 0 := by
  set U : Set B := {b | ∃ c : k, ∃ y ∈ N, b = algebraMap k B c + y} with hU
  have heven : ∀ z : Fin (2 * j) → B, (∀ i, z i ∈ U) → standardPolynomial z = 0 := by
    intro z hz
    choose c y hy hzy using hz
    have : z = fun i => algebraMap k B (c i) + y i := funext hzy
    rw [this, standardPolynomial_add_algebraMap (even_two_mul j)]
    exact standardPolynomial_eq_zero_of_le hj h y hy
  exact standardPolynomial_succ_eq_zero heven x hx

end Algebra

end Langlands.Algebra
