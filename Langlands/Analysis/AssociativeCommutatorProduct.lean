import Langlands.MathlibBase

/-!
# Iterated commutators of a product

If each factor has zero second commutator with a fixed element, the
top commutator of their product applies one commutator to each factor.
The order of the factors is preserved.
-/

open scoped Nat

namespace Langlands.Analysis

section

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]

/-- The linear map on an associative algebra given by commutation with `L`. -/
def associativeCommutator (L : A) : Module.End R A :=
  LinearMap.mulLeft R L - LinearMap.mulRight R L

@[simp]
theorem associativeCommutator_apply (L a : A) :
    associativeCommutator (R := R) L a = L * a - a * L := rfl

theorem associativeCommutator_mul (L a b : A) :
    associativeCommutator (R := R) L (a * b) =
      associativeCommutator (R := R) L a * b + a * associativeCommutator (R := R) L b := by
  simp only [associativeCommutator_apply]
  noncomm_ring

/-- Iterating the commutator on a product whose first factor has zero
second commutator leaves two terms in the Leibniz expansion. -/
theorem associativeCommutator_pow_succ_mul (L a b : A)
    (ha : ((associativeCommutator (R := R) L) ^ 2) a = 0) (k : ℕ) :
    let δ := associativeCommutator (R := R) L
    (δ ^ (k + 1)) (a * b) = a * (δ ^ (k + 1)) b + (k + 1) • (δ a * (δ ^ k) b) := by
  let δ := associativeCommutator (R := R) L
  change (δ ^ 2) a = 0 at ha
  have ha' : δ (δ a) = 0 := by
    rw [pow_two, Module.End.mul_apply] at ha
    exact ha
  change (δ ^ (k + 1)) (a * b) = a * (δ ^ (k + 1)) b + (k + 1) • (δ a * (δ ^ k) b)
  induction k with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero, Module.End.one_apply, one_nsmul, add_comm] using
      associativeCommutator_mul (R := R) L a b
  | succ k ih =>
    rw [pow_succ' δ (k + 1), Module.End.mul_apply, ih, map_add, map_nsmul]
    have hmul (c d : A) : δ (c * d) = δ c * d + c * δ d :=
      associativeCommutator_mul (R := R) L c d
    simp only [hmul, ha', zero_mul, zero_add, Module.End.mul_apply, add_nsmul, one_nsmul]
    have he : δ ((δ ^ k) b) = (δ ^ (k + 1)) b := by rw [pow_succ', Module.End.mul_apply]
    rw [he]
    abel

/-- For a list of factors killed by the second commutator, the
commutator of order the list length is the factorial times the ordered
product of the first commutators. The following order is zero. -/
theorem associativeCommutator_pow_list_prod (L : A) (s : List A)
    (hs : ∀ a ∈ s, ((associativeCommutator (R := R) L) ^ 2) a = 0) :
    let δ := associativeCommutator (R := R) L
    (δ ^ s.length) s.prod = s.length ! • (s.map δ).prod ∧
      (δ ^ (s.length + 1)) s.prod = 0 := by
  let δ := associativeCommutator (R := R) L
  change (δ ^ s.length) s.prod = s.length ! • (s.map δ).prod ∧
    (δ ^ (s.length + 1)) s.prod = 0
  induction s with
  | nil => simp [δ]
  | cons a s ih =>
    obtain ⟨hm, hz⟩ := ih fun b hb => hs b (List.mem_cons_of_mem _ hb)
    have ha := hs a (List.mem_cons_self ..)
    have hl := associativeCommutator_pow_succ_mul (R := R) L a s.prod ha s.length
    have hl' := associativeCommutator_pow_succ_mul (R := R) L a s.prod ha (s.length + 1)
    change (δ ^ (s.length + 1)) (a * s.prod) =
      a * (δ ^ (s.length + 1)) s.prod + (s.length + 1) • (δ a * (δ ^ s.length) s.prod) at hl
    change (δ ^ (s.length + 1 + 1)) (a * s.prod) =
      a * (δ ^ (s.length + 1 + 1)) s.prod +
        (s.length + 1 + 1) • (δ a * (δ ^ (s.length + 1)) s.prod) at hl'
    have hzz : (δ ^ (s.length + 1 + 1)) s.prod = 0 := by
      rw [pow_succ', Module.End.mul_apply, hz, map_zero]
    constructor
    · have hscale : δ a * (s.length ! • (s.map δ).prod) = s.length ! • (δ a * (s.map δ).prod) :=
        map_nsmul (LinearMap.mulLeft R (δ a)) _ _
      rw [List.length_cons, List.prod_cons, hl, hm, hz, mul_zero, zero_add, List.map_cons,
        List.prod_cons, hscale, Nat.factorial_succ, mul_nsmul']
    · rw [List.length_cons, List.prod_cons, hl', hz, hzz, mul_zero, mul_zero, nsmul_zero, add_zero]

end

end Langlands.Analysis
