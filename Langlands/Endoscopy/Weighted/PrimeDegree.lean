import Langlands.Endoscopy.Weighted.PrimeDescent
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Real.Sqrt

/-! # Prime power degrees and the half-discriminant -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PrimeDescent
open Filter

/-- Extension degree at the auxiliary prime `ℓ` for period `m`. -/
def degree (m ℓ : ℕ) : ℕ := ℓ ^ (2 * Nat.totient m)

variable {m q ℓ : ℕ}

theorem degree_pos (m : ℕ) (hp : ℓ.Prime) : 0 < degree m ℓ := pow_pos hp.pos _

theorem degree_ge (hm : 0 < m) (ℓ : ℕ) : ℓ ≤ degree m ℓ :=
  Nat.le_self_pow (Nat.mul_pos (by decide) (Nat.totient_pos.mpr hm)).ne' _

theorem degree_modEq (hm : 0 < m) (hp : ℓ.Prime) (hl : m < ℓ) :
    degree m ℓ ≡ 1 [MOD m] := by
  rw [degree, Nat.mul_comm, pow_mul]
  simpa using (Nat.ModEq.pow_totient (Nat.coprime_of_lt_prime hm.ne' hl hp)).pow 2

theorem degree_pow {M : Type*} [Monoid M] {g : M} (hg : g ^ m = 1)
    (hm : 0 < m) (hp : ℓ.Prime) (hl : m < ℓ) : g ^ degree m ℓ = g := by
  obtain ⟨k, hk⟩ := (degree_modEq hm hp hl).symm.dvd'
  have := degree_pos m hp
  rw [show degree m ℓ = 1 + m * k by omega, pow_add, pow_one, pow_mul, hg, one_pow, mul_one]

theorem degree_large (hm : 0 < m) (hq : 1 < q) (r : ℕ) :
    ∀ᶠ ℓ in atTop, r < q ^ degree m ℓ := by
  filter_upwards [eventually_gt_atTop r] with ℓ hl
  exact (hl.trans_le (degree_ge hm ℓ)).trans (Nat.lt_pow_self hq)

/-- The half of the excess degree absorbs the Fermat exponent. -/
theorem degree_shape (m : ℕ) (ho : Odd ℓ) :
    ∃ k : ℕ, degree m ℓ = 1 + 2 * ((ℓ - 1) * k) := by
  have hs : ℓ ^ 2 ≡ 1 [MOD 2 * (ℓ - 1)] := by
    obtain ⟨t, rfl⟩ := ho
    rw [show (2 * t + 1) ^ 2 = 1 + 2 * (2 * t + 1 - 1) * (t + 1) by
      rw [Nat.add_sub_cancel]; ring]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have h : degree m ℓ ≡ 1 [MOD 2 * (ℓ - 1)] := by
    simpa only [degree, pow_mul, one_pow] using hs.pow (Nat.totient m)
  obtain ⟨k, hk⟩ := h.symm.dvd'
  have hp : 0 < degree m ℓ := pow_pos (by obtain ⟨t, rfl⟩ := ho; omega) _
  exact ⟨k, by rw [← Nat.mul_assoc]; omega⟩

theorem half_modEq (m : ℕ) (hq : 0 < q) :
    ∀ᶠ ℓ in atTop, Nat.Prime ℓ → q ^ ((degree m ℓ - 1) / 2) ≡ 1 [MOD ℓ] := by
  filter_upwards [eventually_gt_atTop q, eventually_gt_atTop 2] with ℓ hl hl' hp
  obtain ⟨k, hk⟩ := degree_shape m (hp.odd_of_ne_two hl'.ne')
  have hc := (Nat.coprime_of_lt_prime hq.ne' hl hp).symm
  rw [hk, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 2), pow_mul]
  simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp hc).pow k

theorem of_nat {n : ℕ → ℕ} {a : ℕ}
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → n ℓ ≡ a [MOD ℓ]) :
    PrimeDescent (fun ℓ => (n ℓ : ℂ)) (a : ℂ) := by
  let B := Submodule.span ℤ {(1 : ℂ)}
  refine ⟨B, Submodule.fg_span_singleton _, ?_⟩
  filter_upwards [h] with ℓ h hp
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.mp (h hp).symm
  have hmem : (k : ℂ) ∈ B := by
    simpa using B.smul_mem k (show (1 : ℂ) ∈ B from Submodule.subset_span (by simp))
  refine ⟨1, Nat.coprime_one_right _, k, hmem, ?_⟩
  rw [one_smul, nsmul_eq_mul]
  exact_mod_cast hk

theorem zpow_nat {n : ℕ → ℕ} {a : ℕ} (ha : 0 < a)
    (h : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → n ℓ ≡ a [MOD ℓ]) (d : ℤ) :
    PrimeDescent (fun ℓ => (n ℓ : ℂ) ^ d) ((a : ℂ) ^ d) := by
  have hh (e : ℕ) : ∀ᶠ ℓ in atTop, Nat.Prime ℓ → n ℓ ^ e ≡ a ^ e [MOD ℓ] := by
    filter_upwards [h] with ℓ h hp using (h hp).pow e
  obtain ⟨e, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simpa only [Nat.cast_pow, zpow_natCast] using of_nat (n := fun ℓ => n ℓ ^ e) (hh e)
  · simpa only [Nat.cast_pow, zpow_neg, zpow_natCast] using
      inv_nat (n := fun ℓ => n ℓ ^ e) (pow_pos ha e) (hh e)

/-- Base change raises the residue cardinality to the extension degree.
This treats either sign of the integral valuation exponent. -/
theorem sqrt_zpow (m : ℕ) (hq : 0 < q) (d : ℤ) :
    PrimeDescent (fun ℓ => (Real.sqrt (((q ^ degree m ℓ : ℕ) : ℝ) ^ d) : ℂ))
      (Real.sqrt ((q : ℝ) ^ d) : ℂ) := by
  have hh := zpow_nat (n := fun ℓ => q ^ ((degree m ℓ - 1) / 2))
    (by decide : 0 < 1) (half_modEq m hq) d
  simp only [Nat.cast_one, one_zpow] at hh
  have h := hh.mul_left (Real.sqrt ((q : ℝ) ^ d) : ℂ)
  rw [mul_one] at h
  apply h.congr
  filter_upwards [eventually_gt_atTop 2] with ℓ hl hp
  obtain ⟨k, hk⟩ := degree_shape m (hp.odd_of_ne_two hl.ne')
  have hs (x : ℝ) : (x ^ 2) ^ d = (x ^ d) ^ 2 := by rw [sq, mul_zpow, sq]
  rw [hk, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.cast_pow (α := ℝ), pow_add, pow_one, Nat.mul_comm 2, pow_mul (q : ℝ),
    mul_zpow, hs, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity), Complex.ofReal_mul, Complex.ofReal_zpow,
    Complex.ofReal_pow, Complex.ofReal_natCast, Nat.cast_pow]

end Langlands.Endoscopy.Weighted.PrimeDescent
