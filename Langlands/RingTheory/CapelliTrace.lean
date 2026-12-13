import Langlands.RingTheory.AlternatingTrace
import Langlands.RingTheory.TwistedCocentre
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.List.OfFn

/-! # Alternating products and matrix traces -/

noncomputable section

namespace Langlands

open Finset Function TwistedCocentre

variable (K : Type*) [Field K] {A B : Type*} [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] {n : ℕ}

/-- Alternating noncommutative product with fixed left and right multipliers
at each position. -/
def capelli (l r : Fin n → A) : A [⋀^Fin n]→ₗ[K] A :=
  MultilinearMap.alternatization <| (MultilinearMap.mkPiAlgebraFin K n A).compLinearMap
    (fun i => (LinearMap.mulRight K (r i)).comp (LinearMap.mulLeft K (l i)))

theorem capelli_apply (l r x : Fin n → A) :
    capelli K l r x = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
      (List.ofFn fun i => l i * x (σ i) * r i).prod := by
  rw [capelli, MultilinearMap.alternatization_apply]
  rfl

variable {K}

theorem map_capelli (φ : A →ₐ[K] B) (l r x : Fin n → A) :
    φ (capelli K l r x) = capelli K (φ ∘ l) (φ ∘ r) (φ ∘ x) := by
  simp only [capelli_apply, map_sum, map_zsmul, map_list_prod, List.map_ofFn,
    Function.comp_def, map_mul]

/-- In a representation of bounded dimension the sum over insertions of `y`
into the alternating product evaluates to a scalar multiple of the product. -/
theorem map_capelli_variation {m : Type*} [Fintype m] [DecidableEq m]
    (φ : A →ₐ[K] Matrix m m K) (h : Fintype.card m * Fintype.card m ≤ n)
    (l r x : Fin n → A) (y : A) :
    φ (∑ i, capelli K l r (update x i (y * x i))) =
      ((Fintype.card m : K) * (φ y).trace) • φ (capelli K l r x) := by
  rw [map_sum, map_capelli, ← sum_update_mul_eq_trace (by rwa [Fintype.card_fin])]
  refine sum_congr rfl fun i _ => ?_
  rw [map_capelli]
  apply congrArg (capelli K (φ ∘ l) (φ ∘ r))
  funext j
  by_cases hji : j = i
  · subst j; simp
  · simp [hji]

open Matrix in
/-- Matrix units can isolate the identity permutation on any list of distinct
matrix positions. This works over every field. -/
theorem exists_capelli_eq_single {m : Type*} [Fintype m] [DecidableEq m]
    (K : Type*) [Field K] (hn : n ≠ 0) (e : Fin n ↪ m × m) (a : m) :
    ∃ l r x : Fin n → Matrix m m K, capelli K l r x = single a a (1 : K) := by
  let l (i : Fin n) := single a (e i).1 (1 : K)
  let r (i : Fin n) := single (e i).2 a (1 : K)
  let x (i : Fin n) := single (e i).1 (e i).2 (1 : K)
  refine ⟨l, r, x, ?_⟩
  rw [capelli_apply, sum_eq_single 1]
  · have hid : IsIdempotentElem (single a a (1 : K)) := by
      simp [IsIdempotentElem, single_mul_single_same]
    simp [l, r, x, single_mul_single_same, List.ofFn_const, hid.pow_eq hn]
  · intro σ _ hne
    obtain ⟨i, hi⟩ : ∃ i, i ≠ σ i := by
      by_contra! h
      exact hne (Equiv.ext fun i => (h i).symm)
    have hz : l i * x (σ i) * r i = 0 := by
      dsimp [l, r, x]
      by_cases h : (e i).1 = (e (σ i)).1
      · have h' : (e (σ i)).2 ≠ (e i).2 := fun hh => hi (e.injective (Prod.ext h hh.symm))
        rw [h, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h']
      · rw [single_mul_single_of_ne _ _ _ _ h, zero_mul]
    rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, hz⟩), smul_zero]
  · simp

private theorem prod_update_factors (x : Fin n → A) (j : Fin n) (u v : A) :
    ∃ b c : A, ∀ y : A, (List.ofFn (update x j (u * y * v))).prod = b * y * c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨u, v * (List.ofFn fun i : Fin n => x i.succ).prod, fun y => ?_⟩
      simp [List.ofFn_succ, mul_assoc]
    | succ j =>
      obtain ⟨b, c, he⟩ := ih (fun i => x i.succ) j
      refine ⟨x 0 * b, c, fun y => ?_⟩
      have eq : (fun i : Fin n => update x j.succ (u * y * v) i.succ) =
          update (fun i => x i.succ) j (u * y * v) := by
        funext i
        by_cases h : i = j
        · subst j; simp
        · simp [h]
      rw [List.ofFn_succ, List.prod_cons, eq, he, update_of_ne (Fin.succ_ne_zero _).symm]
      simp only [mul_assoc]

private theorem capelli_term_factors (l r x : Fin n → A) (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    ∃ b c : A, ∀ y : A, (List.ofFn fun j =>
      l j * update x i (y * x i) (σ j) * r j).prod = b * y * c := by
  obtain ⟨b, c, he⟩ := prod_update_factors (fun j => l j * x (σ j) * r j) (σ.symm i)
    (l (σ.symm i)) (x i * r (σ.symm i))
  refine ⟨b, c, fun y => ?_⟩
  rw [← he]
  apply congrArg (fun w : Fin n → A => (List.ofFn w).prod)
  funext j
  by_cases h : j = σ.symm i
  · subst j; simp [mul_assoc]
  · simp [h, show σ j ≠ i from mt σ.eq_symm_apply.mpr h]

/-- The cocentre class of the sum of insertions is represented by left
multiplication by a single element, independently of the inserted argument. -/
theorem exists_capelli_multiplier (K : Type*) [Field K] [Algebra K A] (l r x : Fin n → A) :
    ∃ t : A, ∀ y : A, mk id (t * y) = mk id (∑ i, capelli K l r (update x i (y * x i))) := by
  choose b c he using capelli_term_factors l r x
  refine ⟨∑ i, ∑ σ, (Equiv.Perm.sign σ : ℤ) • (c i σ * b i σ), fun y => ?_⟩
  simp only [sum_mul, mk_sum, capelli_apply, he, smul_mul_assoc, map_zsmul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => ?_
  rw [mul_assoc]
  exact congrArg (fun z => (Equiv.Perm.sign σ : ℤ) • z) (mk_mul_comm id (c i σ) (b i σ * y))

/-- Alternation forces a polynomial identity in small matrix algebras. -/
theorem capelli_eq_zero_of_card_lt {m : Type*} [Fintype m] [DecidableEq m]
    (h : Fintype.card m * Fintype.card m < n) (l r : Fin n → Matrix m m K) :
    capelli K l r = 0 := by
  apply (Matrix.stdBasis K m m).ext_alternating
  intro v hv
  have hle := Fintype.card_le_of_injective v hv
  rw [Fintype.card_fin, Fintype.card_prod] at hle
  exact False.elim (h.not_ge hle)

end Langlands
