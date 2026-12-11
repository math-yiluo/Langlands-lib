import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Operator identities for `𝔰𝔩_2`-strings

Elementary identities in an associative algebra and its modules, used to show that the lower
Verma quotients of `𝔤𝔩_n(ℂ)` are finite-dimensional: the commutation of a power `x^N` past an
element `y` with `[x, [x, [x, y]]] = 0`, and the strings of a primitive vector of an
`𝔰𝔩_2`-triple.
-/

noncomputable section

namespace Langlands.Archimedean.GLPRV

set_option autoImplicit false

section RingIdentity

variable {A : Type*} [Ring A]

/-- If `b = [x, [x, y]]` commutes with `x`, then
`x^(N+2) y = y x^(N+2) + (N+2) [x,y] x^(N+1) + T_N b x^N` with `T_N = (N+2)(N+1)/2`. -/
theorem pow_mul_of_ad_cube (x y : A) (hb : x * (x * (x * y - y * x) - (x * y - y * x) * x) =
    (x * (x * y - y * x) - (x * y - y * x) * x) * x) (N : ℕ) :
    x ^ (N + 2) * y = y * x ^ (N + 2) + (N + 2 : ℕ) • ((x * y - y * x) * x ^ (N + 1)) +
      ((N + 2) * (N + 1) / 2 : ℕ) • ((x * (x * y - y * x) - (x * y - y * x) * x) * x ^ N) := by
  set a := x * y - y * x with ha
  set b := x * a - a * x with hbdef
  have hxy : x * y = y * x + a := by rw [ha]; abel
  have hxa : x * a = a * x + b := by rw [hbdef]; abel
  induction N with
  | zero =>
    simp only [zero_add, pow_two, pow_one, pow_zero, mul_one]
    rw [show (2 * 1 / 2 : ℕ) = 1 by norm_num, one_smul, mul_assoc, hxy, mul_add, ← mul_assoc,
      hxy, add_mul, mul_assoc, hxa, two_nsmul]
    abel
  | succ N ih =>
    have e : (N + 1 + 2) * (N + 1 + 1) / 2 = (N + 2) * (N + 1) / 2 + (N + 2) := by
      rw [show (N + 1 + 2) * (N + 1 + 1) = (N + 2) * (N + 1) + (N + 2) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos]
    rw [pow_succ', mul_assoc, ih, mul_add, mul_add, ← mul_assoc, hxy, add_mul, mul_assoc,
      ← pow_succ', mul_smul_comm, ← mul_assoc x a, hxa, mul_smul_comm, ← mul_assoc x b, hb, e,
      add_smul]
    simp only [add_mul, mul_assoc, ← pow_succ']
    rw [show N + 1 + 2 = N + 3 by ring, show N + 1 + 1 = N + 2 by ring]
    simp only [succ_nsmul, add_smul, smul_add]
    abel

end RingIdentity

section Strings

variable {A : Type*} [Ring A] [Algebra ℂ A] {M : Type*} [AddCommGroup M] [Module A M]
  [Module ℂ M] [IsScalarTower ℂ A M]

/-- For a primitive vector `u` (`x u = 0`, `h u = c u`) of an `𝔰𝔩_2`-triple,
`x y^(t+1) u = (t+1)(c - t) y^t u`. -/
theorem x_mul_y_pow_smul (x y h : A) (hxy : x * y - y * x = h) (hhy : h * y - y * h = -(2 : ℂ) • y)
    (u : M) (c : ℂ) (hxu : x • u = 0) (hhu : h • u = c • u) (t : ℕ) :
    x • (y ^ (t + 1) • u) = (((t : ℂ) + 1) * (c - t)) • (y ^ t • u) := by
  have hhyt : ∀ s : ℕ, h • (y ^ s • u) = (c - 2 * s) • (y ^ s • u) := by
    intro s
    induction s with
    | zero => simp [hhu]
    | succ s ihs =>
      have hhy' : h * y = y * h + (-(2 : ℂ)) • y := by rw [← hhy]; abel
      rw [pow_succ', mul_smul, ← mul_smul h y, hhy', add_smul, mul_smul, ihs, smul_comm y,
        smul_assoc, ← add_smul]
      congr 1
      push_cast
      ring
  induction t with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_smul, Nat.cast_zero, sub_zero]
    rw [← mul_smul, show x * y = y * x + h by rw [← hxy]; abel, add_smul, mul_smul, hxu,
      smul_zero, zero_add, hhu]
    simp
  | succ t ih =>
    rw [pow_succ' y (t + 1), mul_smul, ← mul_smul x y, show x * y = y * x + h by rw [← hxy]; abel,
      add_smul, mul_smul, ih, smul_comm y, ← mul_smul y (y ^ t), ← pow_succ', hhyt, ← add_smul]
    congr 1
    push_cast
    ring

/-- A primitive vector `u ≠ 0` with `y^N u = 0` has weight `c = N₀ - 1` for the least such
`N₀`, and `y^t u ≠ 0` for `t ≤ c`. Stated as: there is `m : ℕ` with `c = m`, `y^t u ≠ 0` for
all `t ≤ m`, and `y^(m+1) u = 0`. -/
theorem primitive_string (x y h : A) (hxy : x * y - y * x = h)
    (hhy : h * y - y * h = -(2 : ℂ) • y) (u : M) (hu : u ≠ 0) (c : ℂ) (hxu : x • u = 0)
    (hhu : h • u = c • u) (hnil : ∃ N : ℕ, y ^ N • u = 0) :
    ∃ m : ℕ, c = m ∧ (∀ t ≤ m, y ^ t • u ≠ 0) ∧ y ^ (m + 1) • u = 0 := by
  classical
  let N₀ := Nat.find hnil
  have hN₀ : y ^ N₀ • u = 0 := Nat.find_spec hnil
  have hmin : ∀ t < N₀, y ^ t • u ≠ 0 := fun t ht => Nat.find_min hnil ht
  have hpos : 0 < N₀ := by
    rcases Nat.eq_zero_or_pos N₀ with h0 | h0
    · rw [h0, pow_zero, one_smul] at hN₀; exact absurd hN₀ hu
    · exact h0
  obtain ⟨m, hm⟩ : ∃ m, N₀ = m + 1 := ⟨N₀ - 1, by omega⟩
  have key := x_mul_y_pow_smul x y h hxy hhy u c hxu hhu m
  rw [← hm, hN₀, smul_zero] at key
  have hne : y ^ m • u ≠ 0 := hmin m (by omega)
  have hcoef : ((m : ℂ) + 1) * (c - m) = 0 := by
    by_contra hc
    apply hne
    have := congrArg (fun z => (((m : ℂ) + 1) * (c - m))⁻¹ • z) key.symm
    simp [smul_smul] at this
    refine this.resolve_left ?_
    rintro ((h' | h') | (h' | h')) <;> exact hc (by rw [h']; ring)
  have h1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  refine ⟨m, ?_, fun t ht => hmin t (by omega), by rw [← hm]; exact hN₀⟩
  have := (mul_eq_zero.mp hcoef).resolve_left h1
  linear_combination this

end Strings

end Langlands.Archimedean.GLPRV
