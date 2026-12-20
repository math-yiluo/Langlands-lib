import Langlands.Ngo.Counting.ScaledDegreeComparison
import Langlands.Ngo.Counting.LatticeComparisonProof
import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.Finite.Basic

/-! # Recovering scaled degree masses from their values in large degrees -/

namespace Langlands.Ngo.Counting

universe u v

/-- Clear the denominator of the value at the fixed degree as well as the
one for the difference. The resulting denominator is independent of `p`. -/
private theorem scaled_congr {K : Type*} [Field K] [CharZero K]
    (φ : K →ₗ[ℚ] ℚ) (b n : ℕ) {x y : K} {d p : ℕ} {z : ℤ} (hp : p.Prime)
    (hz : (d : ℚ) * (φ y - φ x) = p * (z : ℚ)) :
    ∃ w : ℤ, ((d * (φ x).den : ℕ) : ℚ) *
      (φ ((b : K) ^ (n * p) * y) - φ ((b : K) ^ n * x)) = p * (w : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod : b ^ n ≡ b ^ (n * p) [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, pow_mul, Nat.cast_pow (b ^ n), ZMod.pow_card]
  obtain ⟨t, ht⟩ := Nat.modEq_iff_dvd.mp hmod
  have hpow : (b : ℚ) ^ (n * p) - (b : ℚ) ^ n = p * (t : ℚ) := by exact_mod_cast ht
  have eval (i : ℕ) (a : K) : φ ((b : K) ^ i * a) = (b : ℚ) ^ i * φ a := by
    rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  refine ⟨((φ x).den : ℤ) * (b : ℤ) ^ (n * p) * z + (d : ℤ) * (φ x).num * t, ?_⟩
  rw [eval, eval, Nat.cast_mul]
  calc
    _ = (φ x).den * (b : ℚ) ^ (n * p) * (d * (φ y - φ x)) +
        d * ((φ x).den * φ x) * ((b : ℚ) ^ (n * p) - (b : ℚ) ^ n) := by ring
    _ = _ := by rw [hz, Rat.den_mul_eq_num, hpow]; push_cast; ring

open private mass_congr prime_dvd from Langlands.Ngo.Counting.LatticeComparisonProof

/-- Eventual equality of the two normalized masses scaled by powers of
arbitrary natural numbers implies equality in every positive degree. -/
theorem scaledDegreeComparison : ScaledDegreeComparisonStatement.{u, v} := by
  intro k _ _ G G' _ _ _ _ X X' _ _ a a' ha hl ha' hl' σ σ'
  obtain ⟨hf, h⟩ := mass_congr.{u, v} k G X a ha hl
  obtain ⟨hf', h'⟩ := mass_congr.{u, v} k G' X' a' ha' hl'
  refine ⟨hf, hf', ?_⟩
  intro K _ _ χ χ' hχ hχ' ho ho' b b' N heq n hn
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (sub_ne_zero.mpr hne)
  rw [map_sub] at hφ
  obtain ⟨d, m, hd, hm, H⟩ := h K χ hχ ho φ n hn
  obtain ⟨e, r, he, hr, H'⟩ := h' K χ' hχ' ho' φ n hn
  let D := d * (φ (degreeMass k G a χ hχ n (hf _ hn))).den
  let E := e * (φ (degreeMass k G' a' χ' hχ' n (hf' _ hn))).den
  have hDE : 0 < D * E :=
    Nat.mul_pos (Nat.mul_pos hd (Rat.den_pos _)) (Nat.mul_pos he (Rat.den_pos _))
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N (D * E))
    (Nat.mul_pos hm hr).ne'
  obtain ⟨z, hz⟩ := H p hp (hmod.of_dvd (dvd_mul_right m r))
  obtain ⟨t, ht⟩ := H' p hp (hmod.of_dvd (dvd_mul_left r m))
  obtain ⟨_, hD⟩ := scaled_congr φ b n hp hz
  obtain ⟨_, hE⟩ := scaled_congr φ b' n hp ht
  have hN : N ≤ n * p := (le_max_left N _).trans (hgt.le.trans (Nat.le_mul_of_pos_left p hn))
  rw [heq _ (Nat.mul_pos hn hp.pos) hN] at hD
  exact (not_le_of_gt ((le_max_right N _).trans_lt hgt))
    (Nat.le_of_dvd hDE (prime_dvd hφ hD hE))

end Langlands.Ngo.Counting
