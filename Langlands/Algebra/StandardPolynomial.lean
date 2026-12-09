import Langlands.MathlibBase

/-!
# The standard polynomial and prime rings satisfying it

The standard polynomial of degree `n` is
`s_n(x_0, …, x_{n-1}) = ∑_σ sign(σ) x_{σ 0} ⋯ x_{σ (n-1)}`.
This module proves:

* `map_standardPolynomial`: ring homomorphisms commute with `s_n`;
* `standardPolynomial_eq_zero_of_finrank_lt`: `s_n` vanishes on a finite-dimensional algebra
  of dimension `< n` (it is alternating multilinear);
* `standardPolynomial_mem_of_rank_le`: if a left ideal `𝔪` of a `k`-algebra `B` has
  `dim_k (B ⧸ 𝔪) ≤ N` and `N * N < n`, then every value of `s_n` on `B` lies in `𝔪`;
* `false_of_staircase`: a ring in which a subring `A` is prime (`a A b ≠ 0` for nonzero
  `a, b ∈ A`) and satisfies `s_{2k+1}` contains no `k + 1` nonzero, mutually orthogonal
  elements `F_i ∈ A` with `x F_i F_i = 0 → x F_i = 0`.
-/

noncomputable section

open Equiv

namespace Langlands.Algebra

section Ring

variable {R : Type*} [Ring R]

/-- The standard polynomial `s_n(x) = ∑_σ sign(σ) x_{σ 0} ⋯ x_{σ (n-1)}`. -/
def standardPolynomial {n : ℕ} (x : Fin n → R) : R :=
  ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤˣ) : ℤ) • (List.ofFn fun i => x (σ i)).prod

/-- Ring homomorphisms commute with the standard polynomial. -/
theorem map_standardPolynomial {S : Type*} [Ring S] (f : R →+* S) {n : ℕ} (x : Fin n → R) :
    f (standardPolynomial x) = standardPolynomial (fun i => f (x i)) := by
  simp only [standardPolynomial, map_sum, map_zsmul, map_list_prod, List.map_ofFn,
    Function.comp_def]

/-- A list whose product has two adjacent factors with zero product has zero product. -/
theorem list_prod_eq_zero_of_adjacent :
    ∀ (L : List R) (i : ℕ) (h : i + 1 < L.length), L[i] * L[i + 1] = 0 → L.prod = 0
  | [], i, h, _ => by simp at h
  | [_], i, h, _ => by simp at h
  | a :: b :: L, 0, _, hab => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab
      simp [List.prod_cons, ← mul_assoc, hab]
  | a :: b :: L, i + 1, h, hab => by
      have h' : i + 1 < (b :: L).length := by simpa using h
      have := list_prod_eq_zero_of_adjacent (b :: L) i h' (by simpa using hab)
      rw [List.prod_cons, this, mul_zero]

omit [Ring R] in
/-- `List.ofFn` of a function of the index value is a map over `List.range`. -/
theorem ofFn_eq_map_range {n : ℕ} (y : ℕ → R) :
    (List.ofFn fun l : Fin n => y l) = (List.range n).map y := by
  apply List.ext_getElem <;> simp

/-- A permutation of `Fin n` other than the identity has a descent. -/
theorem exists_descent {n : ℕ} (σ : Perm (Fin n)) (hσ : σ ≠ 1) :
    ∃ i : ℕ, ∃ h : i + 1 < n, σ ⟨i + 1, h⟩ < σ ⟨i, by omega⟩ := by
  cases n with
  | zero => exact absurd (Subsingleton.elim σ 1) hσ
  | succ n =>
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hmono : StrictMono σ := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    have h1 : σ i.castSucc ≤ σ i.succ := hcon i.val (by omega)
    have hne : σ i.castSucc ≠ σ i.succ := by
      intro he
      have := σ.injective he
      exact absurd (congrArg Fin.val this) (by simp)
    exact lt_of_le_of_ne h1 hne
  apply hσ
  have : (σ : Fin (n + 1) → Fin (n + 1)) = id := by
    let e : Fin (n + 1) ≃o Fin (n + 1) := StrictMono.orderIsoOfSurjective σ hmono σ.surjective
    have := Subsingleton.elim e (OrderIso.refl _)
    funext i
    exact congrArg (fun f : Fin (n + 1) ≃o Fin (n + 1) => f i) this
  ext i
  simp [this]

end Ring

section Algebra

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B]

theorem standardPolynomial_eq_alternatization {n : ℕ} (x : Fin n → B) :
    standardPolynomial x =
      MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin k n B) x := by
  rw [MultilinearMap.alternatization_apply, standardPolynomial]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]

/-- The standard polynomial vanishes on an algebra of dimension `< n`. -/
theorem standardPolynomial_eq_zero_of_finrank_lt [FiniteDimensional k B] {n : ℕ}
    (hn : Module.finrank k B < n) (x : Fin n → B) : standardPolynomial x = 0 := by
  rw [standardPolynomial_eq_alternatization (k := k)]
  apply AlternatingMap.map_linearDependent
  intro hli
  have := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at this
  omega

/-- Values of `s_n` lie in every left ideal of codimension `≤ N` when `N * N < n`. -/
theorem standardPolynomial_mem_of_rank_le (𝔪 : Ideal B) (N : ℕ)
    (hN : Module.rank k (B ⧸ 𝔪) ≤ N) {n : ℕ} (hn : N * N < n) (x : Fin n → B) :
    standardPolynomial x ∈ 𝔪 := by
  have hfin : FiniteDimensional k (B ⧸ 𝔪) :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hN (Cardinal.natCast_lt_aleph0))
  have hle : Module.finrank k (B ⧸ 𝔪) ≤ N := Module.finrank_le_of_rank_le hN
  let ρ : B →ₐ[k] Module.End k (B ⧸ 𝔪) := Algebra.lsmul k k (B ⧸ 𝔪)
  have hdim : Module.finrank k (Module.End k (B ⧸ 𝔪)) < n := by
    rw [Module.finrank_linearMap]
    calc Module.finrank k (B ⧸ 𝔪) * Module.finrank k (B ⧸ 𝔪) ≤ N * N :=
          Nat.mul_le_mul hle hle
      _ < n := hn
  have h0 : ρ (standardPolynomial x) = 0 := by
    rw [show (ρ : B → Module.End k (B ⧸ 𝔪)) = (ρ.toRingHom : B → _) from rfl,
      map_standardPolynomial]
    exact standardPolynomial_eq_zero_of_finrank_lt hdim _
  have h1 : ρ (standardPolynomial x) (Submodule.Quotient.mk 1) = 0 := by rw [h0]; rfl
  rw [Algebra.lsmul_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero] at h1
  exact h1

end Algebra

section Staircase

variable {R : Type*} [Ring R]

/-- The partial staircase products used in `false_of_staircase`. -/
theorem exists_staircase (A : Subring R)
    (hprime : ∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0)
    (k : ℕ) (F : ℕ → R) (hFA : ∀ i ≤ k, F i ∈ A) (hFne : ∀ i ≤ k, F i ≠ 0)
    (hsq : ∀ i ≤ k, ∀ x : R, x * F i * F i = 0 → x * F i = 0) :
    ∀ j ≤ k, ∃ y : ℕ → R, (∀ l ≤ 2 * j, y l ∈ A) ∧
      (∀ l ≤ 2 * j, ∃ u, y l = u * F ((l + 1) / 2)) ∧
      (∀ l ≤ 2 * j, ∃ v, y l = F (l / 2) * v) ∧
      ((List.range (2 * j + 1)).map y).prod ≠ 0 ∧ y (2 * j) = F j := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => F 0, fun l _ => hFA 0 (Nat.zero_le _), fun l hl => ⟨1, ?_⟩,
      fun l hl => ⟨1, ?_⟩, ?_, rfl⟩
    · have : l = 0 := by omega
      subst this; simp
    · have : l = 0 := by omega
      subst this; simp
    · simpa using hFne 0 (Nat.zero_le _)
  | succ j ih =>
    intro hj
    obtain ⟨y, hyA, hyu, hyv, hyne, hylast⟩ := ih (by omega)
    set P := ((List.range (2 * j + 1)).map y).prod with hP
    set P' := ((List.range (2 * j)).map y).prod with hP'
    have hPP' : P = P' * F j := by
      rw [hP, hP', show 2 * j + 1 = (2 * j).succ from rfl, List.range_succ, List.map_append,
        List.prod_append]
      simp [hylast]
    have hPF : P * F j ≠ 0 := by
      intro h
      apply hyne
      rw [hPP']
      exact hsq j (by omega) P' (by rw [← hPP']; exact h)
    have hFF : F (j + 1) * F (j + 1) ≠ 0 := by
      intro h
      apply hFne (j + 1) hj
      simpa using hsq (j + 1) hj 1 (by simpa using h)
    have hPA : P ∈ A := by
      apply Subring.list_prod_mem
      intro z hz
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hz
      exact hyA l (by simp at hl; omega)
    obtain ⟨m, hmA, hm⟩ := hprime (P * F j) (A.mul_mem hPA (hFA j (by omega)))
      (F (j + 1) * F (j + 1)) (A.mul_mem (hFA _ hj) (hFA _ hj)) hPF hFF
    refine ⟨fun l => if l ≤ 2 * j then y l else if l = 2 * j + 1 then F j * m * F (j + 1)
      else F (j + 1), ?_, ?_, ?_, ?_, ?_⟩
    · intro l hl
      by_cases h1 : l ≤ 2 * j
      · simp only [h1, ite_true]; exact hyA l h1
      · simp only [h1, ite_false]
        by_cases h2 : l = 2 * j + 1
        · simp only [h2, ite_true]
          exact A.mul_mem (A.mul_mem (hFA j (by omega)) hmA) (hFA _ hj)
        · simp only [h2, ite_false]; exact hFA _ hj
    · intro l hl
      by_cases h1 : l ≤ 2 * j
      · simp only [h1, ite_true]; exact hyu l h1
      · simp only [h1, ite_false]
        by_cases h2 : l = 2 * j + 1
        · simp only [h2, ite_true]
          exact ⟨F j * m, by rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega]⟩
        · simp only [h2, ite_false]
          exact ⟨1, by rw [show (l + 1) / 2 = j + 1 by omega, one_mul]⟩
    · intro l hl
      by_cases h1 : l ≤ 2 * j
      · simp only [h1, ite_true]; exact hyv l h1
      · simp only [h1, ite_false]
        by_cases h2 : l = 2 * j + 1
        · simp only [h2, ite_true]
          exact ⟨m * F (j + 1), by rw [show (2 * j + 1) / 2 = j by omega, mul_assoc]⟩
        · simp only [h2, ite_false]
          exact ⟨1, by rw [show l / 2 = j + 1 by omega, mul_one]⟩
    · have hrange : List.range (2 * (j + 1) + 1) =
          List.range (2 * j + 1) ++ [2 * j + 1, 2 * j + 2] := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 1 + 1).succ by omega, List.range_succ,
          List.range_succ]
        simp
      rw [hrange, List.map_append, List.prod_append]
      have hmap : (List.range (2 * j + 1)).map (fun l => if l ≤ 2 * j then y l
          else if l = 2 * j + 1 then F j * m * F (j + 1) else F (j + 1)) =
          (List.range (2 * j + 1)).map y := by
        apply List.map_congr_left
        intro l hl
        have : l ≤ 2 * j := by simp at hl; omega
        simp [this]
      rw [hmap, ← hP]
      have h3 : ¬ (2 * j + 2 ≤ 2 * j) := by omega
      have h4 : ¬ (2 * j + 1 ≤ 2 * j) := by omega
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3, h4, ite_false,
        ite_true, mul_one, show 2 * j + 2 ≠ 2 * j + 1 by omega]
      intro h
      apply hm
      rw [← h]
      noncomm_ring
    · have h3 : ¬ (2 * (j + 1) ≤ 2 * j) := by omega
      simp [h3, show 2 * (j + 1) ≠ 2 * j + 1 by omega]

/-- **Staircase lemma.** If a subring `A` is prime and satisfies the standard identity
`s_{2k+1}`, there are no `k + 1` nonzero mutually orthogonal elements of `A` that are
"semiprime" in the sense `x F F = 0 → x F = 0`. -/
theorem false_of_staircase (A : Subring R)
    (hprime : ∀ a ∈ A, ∀ b ∈ A, a ≠ 0 → b ≠ 0 → ∃ m ∈ A, a * m * b ≠ 0)
    (k : ℕ) (hPI : ∀ x : Fin (2 * k + 1) → R, (∀ i, x i ∈ A) → standardPolynomial x = 0)
    (F : ℕ → R) (hFA : ∀ i ≤ k, F i ∈ A) (hFne : ∀ i ≤ k, F i ≠ 0)
    (horth : ∀ i ≤ k, ∀ j ≤ k, i ≠ j → F i * F j = 0)
    (hsq : ∀ i ≤ k, ∀ x : R, x * F i * F i = 0 → x * F i = 0) : False := by
  obtain ⟨y, hyA, hyu, hyv, hyne, -⟩ :=
    exists_staircase A hprime k F hFA hFne hsq k le_rfl
  have hzero := hPI (fun l => y l) (fun l => hyA l (by omega))
  rw [standardPolynomial, Finset.sum_eq_single (1 : Perm (Fin (2 * k + 1)))] at hzero
  · apply hyne
    rw [Perm.sign_one, Units.val_one, one_smul] at hzero
    rw [← hzero, ← ofFn_eq_map_range]
    rfl
  · intro σ _ hσ
    obtain ⟨i, hi, hlt⟩ := exists_descent σ hσ
    rw [list_prod_eq_zero_of_adjacent _ i (by simp; omega), smul_zero]
    simp only [List.getElem_ofFn]
    set a := (σ ⟨i, by omega⟩ : ℕ)
    set b := (σ ⟨i + 1, hi⟩ : ℕ)
    have hab : b < a := hlt
    have ha : a < 2 * k + 1 := (σ ⟨i, by omega⟩).isLt
    obtain ⟨u, hu⟩ := hyu a (by omega)
    obtain ⟨v, hv⟩ := hyv b (by omega)
    rw [hu, hv, mul_assoc, ← mul_assoc (F _), horth _ (by omega) _ (by omega) (by omega),
      zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end Staircase

end Langlands.Algebra
