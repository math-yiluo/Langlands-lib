import Langlands.RingTheory.CocentreFrobenius
import Mathlib.Algebra.CharP.Lemmas

/-! # Finite sums of translations on class functions -/

noncomputable section

namespace Langlands

open Finset Function

variable {G F I J : Type*} [Monoid G] [Field F] [Fintype I] [Fintype J]

/-- A finite weighted sum of right translations of a function. -/
def translationSum (x : I → G) (a : I → F) (T : G → F) (g : G) : F :=
  ∑ i, a i * T (g * x i)

theorem translationSum_swap (x : I → G) (a : I → F) (y : J → G) (b : J → F)
    {T : G → F} (h : ∀ g k, T (g * k) = T (k * g)) :
    translationSum x a (translationSum y b T) 1 = translationSum y b (translationSum x a T) 1 := by
  simp only [translationSum, one_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [h, mul_left_comm]

private theorem iterate_translationSum (x : I → G) (a : I → F) (T : G → F) (n : ℕ) (g : G) :
    (translationSum x a)^[n] T g = ∑ w : Fin n → I,
      (List.ofFn (a ∘ w)).prod * T (g * (List.ofFn (x ∘ w)).prod) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', translationSum]
    simp_rw [ih, mul_sum]
    rw [← Fintype.sum_prod_type (fun z : I × (Fin n → I) =>
      a z.1 * ((List.ofFn (a ∘ z.2)).prod * T (g * x z.1 * (List.ofFn (x ∘ z.2)).prod)))]
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => I)) _ _ ?_
    rintro ⟨i, w⟩
    change a i * _ = (List.ofFn (a ∘ Fin.cons i w)).prod * T (g * (List.ofFn (x ∘ Fin.cons i w)).prod)
    simp [List.ofFn_succ, Function.comp_def, mul_assoc]

omit [Field F] in
private theorem class_rotate {n : ℕ} (T : G → F) (h : ∀ g k, T (g * k) = T (k * g))
    (w : Fin n → G) : T (List.ofFn (w ∘ finRotate n)).prod = T (List.ofFn w).prod := by
  cases n with
  | zero => simp
  | succ n =>
    have he (i : Fin n) : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    rw [List.ofFn_succ', List.ofFn_succ (f := w)]
    simp only [Function.comp_apply, he, finRotate_last, List.concat_eq_append,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    exact h _ _

/-- In characteristic `p`, on a class function with values fixed by Frobenius,
`p` translations collapse at the identity to the Frobenius of a single sum. -/
theorem translationSum_prime (p : ℕ) [Fact p.Prime] [CharP F p]
    (x : I → G) (a : I → F) {T : G → F} (h : ∀ g k, T (g * k) = T (k * g))
    (hT : ∀ g, T g ^ p = T g) :
    (translationSum x a)^[p] T 1 = translationSum x a (fun g => T (g ^ p)) 1 ^ p := by
  have hF (z : F) : p • z = 0 := by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [iterate_translationSum]
  simp only [one_mul]
  rw [sum_cyclic_eq_sum_constant hF]
  · simp [comp_def, List.ofFn_const, translationSum, sum_pow_char, mul_pow, hT]
  · intro w
    rw [← comp_assoc, ← comp_assoc, class_rotate T h]
    exact congrArg (· * T (List.ofFn (x ∘ w)).prod) (class_rotate (id : F → F) (fun u v => mul_comm u v) (a ∘ w))

end Langlands
