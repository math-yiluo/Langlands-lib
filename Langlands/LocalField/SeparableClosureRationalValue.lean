import Langlands.LocalField.FiniteGaloisExtensionValuation
import Mathlib.FieldTheory.IsSepClosed

/-! # Every rational value occurs in the separable closure of a local field -/

noncomputable section

universe u

namespace Langlands.LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "ord" => algebraicExtensionAddValuation F (SeparableClosure F)

theorem exists_real_ord {x : Ω} (hx : x ≠ 0) : ∃ r : ℝ, ord x = (r : WithTop ℝ) := by
  have h : ord x ≠ ⊤ := (AddValuation.ne_top_iff _).mpr hx
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h
  exact ⟨r, hr.symm⟩

/-- A root of `X ^ n - x` for `n` invertible divides the value by `n`. -/
theorem exists_ord_div_of_cast_ne_zero {x : Ω} (hx : x ≠ 0) {r : ℝ}
    (hr : ord x = (r : WithTop ℝ)) {n : ℕ} (hn : (n : Ω) ≠ 0) :
    ∃ y : Ω, y ≠ 0 ∧ ord y = ((r / n : ℝ) : WithTop ℝ) := by
  have : NeZero (n : Ω) := ⟨hn⟩
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (by simp)
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq x n
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hy, zero_pow hn0])
  obtain ⟨s, hs⟩ := exists_real_ord hy0
  refine ⟨y, hy0, ?_⟩
  have h := congrArg ord hy
  rw [AddValuation.map_pow, hs, hr, ← WithTop.coe_nsmul] at h
  have h' : (n : ℝ) * s = r := by
    rw [nsmul_eq_mul] at h
    exact_mod_cast h
  rw [hs]
  congr 1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  field_simp
  linarith

/-- In characteristic `p`, an Artin–Schreier root of `X ^ p - X - x` for `x` of negative value
divides the value by `p`. -/
theorem exists_ord_div_char_of_neg {p : ℕ} [CharP Ω p] (hp : 2 ≤ p) {x : Ω} (hx : x ≠ 0)
    {r : ℝ} (hr : ord x = (r : WithTop ℝ)) (hneg : r < 0) :
    ∃ y : Ω, y ≠ 0 ∧ ord y = ((r / p : ℝ) : WithTop ℝ) := by
  obtain ⟨y, hy⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (1 : Ω) (-1) (-x)
    (dvd_refl p) hp (by norm_num)
  have hyx : y ^ p - y = x := by linear_combination hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hx
    rw [← hyx, zero_pow (by omega), sub_zero]
  obtain ⟨s, hs⟩ := exists_real_ord hy0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpow : ord (y ^ p) = (((p : ℝ) * s : ℝ) : WithTop ℝ) := by
    rw [AddValuation.map_pow, hs, ← WithTop.coe_nsmul, nsmul_eq_mul]
  have hs0 : s < 0 := by
    by_contra hs0
    push Not at hs0
    have h1 : ((0 : ℝ) : WithTop ℝ) ≤ ord (y ^ p) := by
      rw [hpow]
      exact_mod_cast mul_nonneg hp0.le hs0
    have h2 : ((0 : ℝ) : WithTop ℝ) ≤ ord y := by rw [hs]; exact_mod_cast hs0
    have h3 := AddValuation.map_le_sub ord h1 h2
    rw [hyx, hr] at h3
    have : (0 : ℝ) ≤ r := by exact_mod_cast h3
    linarith
  have hlt : ord (y ^ p) < ord y := by
    rw [hpow, hs]
    have : (p : ℝ) * s < s := by
      have : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      nlinarith
    exact_mod_cast this
  have hval := AddValuation.map_sub_eq_of_lt_left ord hlt
  rw [hyx, hr, hpow] at hval
  have hps : (p : ℝ) * s = r := by exact_mod_cast hval.symm
  refine ⟨y, hy0, ?_⟩
  rw [hs]
  congr 1
  field_simp
  linarith

/-- In characteristic `p`, every value `r` of a nonzero element gives the value `r / p`. -/
theorem exists_ord_div_char {p : ℕ} [CharP Ω p] (hp : 2 ≤ p) {x : Ω} (hx : x ≠ 0)
    {r : ℝ} (hr : ord x = (r : WithTop ℝ)) :
    ∃ y : Ω, y ≠ 0 ∧ ord y = ((r / p : ℝ) : WithTop ℝ) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · exact exists_ord_div_char_of_neg hp hx hr hneg
  · exact ⟨1, one_ne_zero, by simp⟩
  · have hinv : ord x⁻¹ = ((-r : ℝ) : WithTop ℝ) := by
      rw [AddValuation.map_inv, hr]; rfl
    obtain ⟨y, hy0, hy⟩ := exists_ord_div_char_of_neg hp (inv_ne_zero hx) hinv (by linarith)
    refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
    rw [AddValuation.map_inv, hy]
    have hneg : -(((-r / p : ℝ)) : WithTop ℝ) = ((-(-r / p) : ℝ) : WithTop ℝ) := rfl
    rw [hneg]
    congr 1
    ring

/-- Every value `m / n` with `0 < n` occurs. -/
theorem exists_ord_eq_int_div (m : ℤ) :
    ∀ n : ℕ, 0 < n → ∃ x : Ω, x ≠ 0 ∧ ord x = (((m : ℝ) / n : ℝ) : WithTop ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨x₀, hx₀, hm⟩ := algebraicExtensionAddValuation_exists_integer_value F Ω m
    by_cases hc : (n : Ω) = 0
    · let p := ringChar Ω
      have hpn : p ∣ n := (CharP.cast_eq_zero_iff Ω p n).mp hc
      have hp0 : p ≠ 0 := by
        intro h
        rw [h, zero_dvd_iff] at hpn
        omega
      have hp1 : p ≠ 1 := by
        intro h
        have h1 : ((1 : ℕ) : Ω) = 0 := (CharP.cast_eq_zero_iff Ω p 1).mpr (by rw [h])
        simp at h1
      have hp2 : 2 ≤ p := by omega
      obtain ⟨n₁, hn₁e⟩ := hpn
      have hn₁ : 0 < n₁ := by
        rcases Nat.eq_zero_or_pos n₁ with h | h
        · subst h; omega
        · exact h
      have hlt : n₁ < n := by
        rw [hn₁e]
        have : 1 * n₁ < p * n₁ := Nat.mul_lt_mul_of_pos_right (by omega) hn₁
        simpa using this
      obtain ⟨x₁, hx₁, h₁⟩ := ih n₁ hlt hn₁
      obtain ⟨y, hy0, hy⟩ := exists_ord_div_char hp2 hx₁ h₁
      refine ⟨y, hy0, ?_⟩
      rw [hy, hn₁e]
      congr 1
      push_cast
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
      have : (n₁ : ℝ) ≠ 0 := by exact_mod_cast hn₁.ne'
      field_simp
    · exact exists_ord_div_of_cast_ne_zero hx₀ hm hc

/-- Every rational number is the valuation of a nonzero element of the separable closure. -/
theorem exists_ord_eq_rat (q : ℚ) : ∃ x : Ω, x ≠ 0 ∧ ord x = ((q : ℝ) : WithTop ℝ) := by
  obtain ⟨x, hx, h⟩ := exists_ord_eq_int_div (F := F) q.num q.den q.den_pos
  refine ⟨x, hx, ?_⟩
  rw [h]
  congr 1
  rw [Rat.cast_def]

end Langlands.LocalField
