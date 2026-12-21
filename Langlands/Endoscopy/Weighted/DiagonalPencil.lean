import Langlands.Galois.FiniteField.ComparisonProof
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Frobenius data for a cyclic action on a diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Langlands.Galois.FiniteField

universe u v

/-- The coefficients of the equations `z_σ ^ n = x ^ n + σ(a) y ^ n`,
together with the point at `(x,y) = (0,1)` moved by the specified generator. -/
structure DiagonalPencil (k : Type u) (K : Type v) [Field k] [Finite k] [Field K]
    [Algebra k K] [Finite K] (n : ℕ) where
  a : K
  ne : a ≠ 0
  separate : Function.Injective (fun σ : Gal(K/k) => σ a)
  ζ : K
  primitive : IsPrimitiveRoot ζ n
  z : Gal(K/k) → K
  root (σ) : z σ ^ n = σ a
  frobenius (σ) : arithmetic k K (z σ) =
    (arithmetic k K * σ) ζ * z (arithmetic k K * σ)

namespace DiagonalPencil
variable (k : Type u) (K : Type v) [Field k] [Finite k] [Field K]
  [Algebra k K] [Finite K] {n : ℕ}

private theorem arith_pow (i : ℕ) (x : K) :
    (arithmetic k K ^ i) x = x ^ (Nat.card k ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, arithmetic_apply, ih, ← pow_mul, pow_succ]

private theorem card_gt_one : 1 < Nat.card k := by
  have : 0 < Nat.card k - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
  omega

private theorem twice_le_pow (j : ℕ) : 2 * j ≤ Nat.card k ^ j := by
  have hq : 2 ≤ Nat.card k := card_gt_one k
  apply le_trans _ (Nat.pow_le_pow_left hq j)
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    cases j with
    | zero => decide
    | succ j => omega

private theorem no_short_period (hn : 0 < n) (hd : n ∣ Module.finrank k K) {β : K}
    (hβ : IsPrimitiveRoot β (Nat.card K - 1)) {i j : ℕ}
    (hi : 0 < i) (hij : i ≤ j) (hs : i + j = Module.finrank k K)
    (hf : (arithmetic k K ^ i) (β ^ n) = β ^ n) : False := by
  have hq : 1 < Nat.card k := card_gt_one k
  have hp := one_lt_pow₀ hq hi.ne'
  have hj := twice_le_pow k j
  have hle : n ≤ Nat.card k ^ j := by
    have := Nat.le_of_dvd (show 0 < Module.finrank k K by omega) hd
    omega
  rw [arith_pow, ← pow_mul] at hf
  have hgt : n < n * Nat.card k ^ i := by simpa using Nat.mul_lt_mul_of_pos_left hp hn
  have he : Nat.card K - 1 ∣ n * Nat.card k ^ i - n := by
    have hb := hβ.ne_zero (Nat.sub_pos_of_lt (card_gt_one K)).ne'
    rw [← hβ.pow_eq_one_iff_dvd, pow_sub₀ _ hb hgt.le, hf, mul_inv_cancel₀ (pow_ne_zero n hb)]
  have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) he
  rw [Module.natCard_eq_pow_finrank (K := k) (V := K), ← hs, pow_add, mul_comm] at hu
  have hb := Nat.mul_le_mul_right (Nat.card k ^ i) hle
  by_cases hn1 : n = 1
  · have := Nat.mul_lt_mul_of_pos_right (show n < Nat.card k ^ j by omega)
      (show 0 < Nat.card k ^ i by omega)
    omega
  omega

private theorem distinct (hn : 0 < n) (hd : n ∣ Module.finrank k K) {β : K}
    (hβ : IsPrimitiveRoot β (Nat.card K - 1)) :
    Function.Injective (fun σ : Gal(K/k) => σ (β ^ n)) := by
  intro σ τ h
  have hf : (τ⁻¹ * σ) (β ^ n) = β ^ n := by
    rw [AlgEquiv.mul_apply, show σ (β ^ n) = τ (β ^ n) from h]
    exact τ.symm_apply_apply _
  obtain ⟨⟨i, hi⟩, e⟩ := arithmetic_generates k K (τ⁻¹ * σ)
  change arithmetic k K ^ i = τ⁻¹ * σ at e
  by_cases h0 : i = 0
  · rw [h0, pow_zero] at e
    exact (inv_mul_eq_one.mp e.symm).symm
  rw [← e] at hf
  let j := Module.finrank k K - i
  have hs : j + i = Module.finrank k K := Nat.sub_add_cancel hi.le
  rcases le_total i j with h | h
  · exact (no_short_period k K hn hd hβ (Nat.pos_of_ne_zero h0) h (by omega) hf).elim
  have hj : (arithmetic k K ^ j) (β ^ n) = β ^ n := by
    calc
      _ = (arithmetic k K ^ j) ((arithmetic k K ^ i) (β ^ n)) := by rw [hf]
      _ = β ^ n := by
        rw [← AlgEquiv.mul_apply, ← pow_add, hs, ← arithmetic_order, pow_orderOf_eq_one]
        rfl
  exact (no_short_period k K hn hd hβ (by omega : 0 < j) h hs hj).elim

private theorem twist (hn : 0 < n) (hd : n ∣ Module.finrank k K) (β ζ : K)
    (hζ : IsPrimitiveRoot ζ n) :
    ∃ z : Gal(K/k) → K, (∀ σ, z σ ^ n = σ (β ^ n)) ∧
      ∀ σ, arithmetic k K (z σ) = (arithmetic k K * σ) ζ * z (arithmetic k K * σ) := by
  choose i hi using arithmetic_generates k K
  let c := fun σ => ζ ^ (i σ).val
  have hc (σ : Gal(K/k)) : c (arithmetic k K * σ) = ζ * c σ := by
    have hm : (i (arithmetic k K * σ)).val ≡ (i σ).val + 1 [MOD n] := by
      apply Nat.ModEq.of_dvd (show n ∣ orderOf (arithmetic k K) by rwa [arithmetic_order])
      rw [← pow_eq_pow_iff_modEq, pow_succ', hi, hi]
    exact (pow_eq_pow_of_modEq hm hζ.pow_eq_one).trans (pow_succ' _ _)
  refine ⟨fun σ => σ (β / c σ), fun σ => ?_, fun σ => ?_⟩
  · have he : c σ ^ n = 1 := by
      dsimp [c]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [← map_pow, div_pow, he, div_one]
  · rw [← map_mul, hc, div_mul_eq_div_div_swap, mul_div_cancel₀ _ (hζ.ne_zero hn.ne')]
    rfl

/-- Any finite extension of degree divisible by `n` containing the `n`-th
roots of unity works. -/
theorem nonempty (hn : 0 < n) (hd : n ∣ Module.finrank k K)
    (hu : n ∣ Nat.card K - 1) : Nonempty (DiagonalPencil k K n) := by
  obtain ⟨u, hu'⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hβ : IsPrimitiveRoot (u : K) (Nat.card K - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf, hu', Nat.card_units]
  obtain ⟨m, hm⟩ := hu
  have hp : 0 < Nat.card K - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
  have hζ : IsPrimitiveRoot ((u : K) ^ m) n := hβ.pow hp (hm.trans (mul_comm n m))
  obtain ⟨z, hz, hf⟩ := twist k K hn hd u _ hζ
  exact ⟨⟨_, pow_ne_zero n u.ne_zero, distinct k K hn hd hβ, _, hζ, z, hz, hf⟩⟩

/-- A splitting extension of degree `φ(n) * n` gives the required coefficients. -/
theorem exists_extension (p : ℕ) [Fact p.Prime] [CharP k p] [NeZero n]
    (hp : ¬ p ∣ n) :
    Nonempty (DiagonalPencil k (FiniteField.Extension k p (n.totient * n)) n) := by
  have hc : (Nat.card k).Coprime n := by
    let := ZMod.algebra k p
    rw [← FiniteField.pow_finrank_eq_natCard p k]
    exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd hp).symm
  apply nonempty k _ (NeZero.pos n)
  · rw [FiniteField.finrank_extension]
    exact dvd_mul_left _ _
  · rw [FiniteField.natCard_extension, pow_mul]
    have h := (Nat.ModEq.pow_totient hc).pow n
    rw [one_pow] at h
    exact h.symm.dvd'

end DiagonalPencil
end Langlands.Endoscopy.Weighted
