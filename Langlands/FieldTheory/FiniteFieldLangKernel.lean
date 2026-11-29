import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsSepClosed

/-!
# The kernel of the Lang map `x ↦ x^q - x` of a finite field

Let `k₀` be a finite field with `q` elements and `ι : k₀ →+* F` a ring homomorphism into a field
`F`. Then `x ↦ x^q` is additive on `F`, the solutions of `x^q = x` in `F` are exactly the
elements `ι a`, `a ∈ k₀`, and two solutions of `x^q - x = s` differ by some `ι a`. If `F` is
separably closed, `x^q - x = s` has a solution for every `s`, since `X^q - X - s` is separable.
These are the facts about the Lang isogeny `x ↦ x^q - x` of the additive group over `k₀` used for
Artin–Schreier–Lang equations (Laumon 1987, (1.1.3)).
-/

noncomputable section

open Polynomial

namespace Langlands.FieldTheory

universe u v

variable {k₀ : Type u} [Field k₀] [Finite k₀] {F : Type v} [Field F] (ι : k₀ →+* F)

include ι in
/-- The `q`-th power map of `F` is additive, `q = #k₀`, for any ring homomorphism `k₀ →+* F`. -/
theorem add_pow_card_of_ringHom (x y : F) :
    (x + y) ^ Nat.card k₀ = x ^ Nat.card k₀ + y ^ Nat.card k₀ := by
  have := Fintype.ofFinite k₀
  obtain ⟨p, hp⟩ := CharP.exists k₀
  have : Fact p.Prime := ⟨CharP.char_is_prime k₀ p⟩
  have : CharP F p := charP_of_injective_ringHom ι.injective p
  obtain ⟨m, -, hm⟩ := FiniteField.card k₀ p
  rw [Nat.card_eq_fintype_card, hm, add_pow_char_pow]

include ι in
/-- The `q`-th power map of `F` commutes with subtraction, `q = #k₀`. -/
theorem sub_pow_card_of_ringHom (x y : F) :
    (x - y) ^ Nat.card k₀ = x ^ Nat.card k₀ - y ^ Nat.card k₀ := by
  have := Fintype.ofFinite k₀
  obtain ⟨p, hp⟩ := CharP.exists k₀
  have : Fact p.Prime := ⟨CharP.char_is_prime k₀ p⟩
  have : CharP F p := charP_of_injective_ringHom ι.injective p
  obtain ⟨m, -, hm⟩ := FiniteField.card k₀ p
  rw [Nat.card_eq_fintype_card, hm, sub_pow_char_pow]

include ι in
/-- The cardinality `q = #k₀` is zero in `F`. -/
theorem natCast_card_eq_zero_of_ringHom : (Nat.card k₀ : F) = 0 := by
  have := Fintype.ofFinite k₀
  rw [← map_natCast ι, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero, map_zero]

/-- Every element `ι a` satisfies `(ι a)^q = ι a`. -/
theorem map_pow_card (a : k₀) : ι a ^ Nat.card k₀ = ι a := by
  have := Fintype.ofFinite k₀
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- The solutions of `x^q = x` in `F` are exactly the images of the elements of `k₀`. -/
theorem pow_card_eq_self_iff (x : F) : x ^ Nat.card k₀ = x ↔ ∃ a, ι a = x := by
  classical
  have := Fintype.ofFinite k₀
  refine ⟨fun hx => ?_, fun ⟨a, ha⟩ => ha ▸ map_pow_card ι a⟩
  have hq : 1 < Fintype.card k₀ := Fintype.one_lt_card
  set P : k₀[X] := X ^ Fintype.card k₀ - X with hPdef
  have hmon : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have hroots : P.roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X k₀
  have hcard : Multiset.card P.roots = P.natDegree := by
    rw [hroots, FiniteField.X_pow_card_sub_X_natDegree_eq k₀ hq]
    rfl
  have hP := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard
  rw [hroots] at hP
  have hev := congrArg (Polynomial.eval₂ ι x) hP
  rw [← Finset.prod_eq_multiset_prod, Polynomial.eval₂_finsetProd, hPdef] at hev
  simp only [eval₂_sub, eval₂_X, eval₂_C, eval₂_X_pow] at hev
  rw [← Nat.card_eq_fintype_card, hx, sub_self] at hev
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp hev
  exact ⟨a, (sub_eq_zero.mp ha).symm⟩

/-- Two solutions of `x^q - x = s` differ by the image of an element of `k₀`. -/
theorem exists_eq_sub_of_pow_card_sub_eq {x y s : F} (hx : x ^ Nat.card k₀ - x = s)
    (hy : y ^ Nat.card k₀ - y = s) : ∃ a, ι a = y - x := by
  rw [← pow_card_eq_self_iff ι, sub_pow_card_of_ringHom ι]
  linear_combination hy - hx

/-- Adding the image of an element of `k₀` to a solution of `x^q - x = s` gives a solution. -/
theorem pow_card_sub_add_map {x s : F} (hx : x ^ Nat.card k₀ - x = s) (a : k₀) :
    (x + ι a) ^ Nat.card k₀ - (x + ι a) = s := by
  rw [add_pow_card_of_ringHom ι, map_pow_card]
  linear_combination hx

include ι in
/-- The Lang polynomial `X^q - X - C s` is separable, its derivative being `-1`. -/
theorem separable_X_pow_card_sub_X_sub_C (s : F) :
    (X ^ Nat.card k₀ - X - C s : F[X]).Separable := by
  rw [separable_def]
  convert isCoprime_one_right.neg_right (R := F[X]) using 1
  rw [derivative_sub, derivative_sub, derivative_X, derivative_X_pow, derivative_C,
    natCast_card_eq_zero_of_ringHom ι, C_0, zero_mul, zero_sub, sub_zero]

include ι in
/-- In a separably closed field the Lang equation `x^q - x = s` has a solution for every `s`. -/
theorem exists_pow_card_sub_eq [IsSepClosed F] (s : F) : ∃ x : F, x ^ Nat.card k₀ - x = s := by
  have hq : 1 < Nat.card k₀ := Finite.one_lt_card
  have hdeg : (X ^ Nat.card k₀ - X - C s : F[X]).degree = Nat.card k₀ := by
    rw [sub_sub, degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    rw [degree_X_add_C]
    exact_mod_cast hq
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root _ (by rw [hdeg]; exact_mod_cast hq.ne_bot)
    (separable_X_pow_card_sub_X_sub_C ι s)
  refine ⟨x, ?_⟩
  simpa [sub_eq_zero] using hx

end Langlands.FieldTheory
