import Langlands.KTheory.MooreSymbol.UnitLevels

/-!
# The `p`-th power map on principal unit levels

For a prime `p`, a unit `w ∈ U_m` with `m ≥ 1` and a level `L` with `m ≤ L ≤ p * m` and
`ν(p) ≤ exp (-(L - m))`, the binomial expansion of `(1 + π ^ m a) ^ p` shows that `w ^ p ∈ U_L`
with graded coordinate
`res (p / π ^ (L - m)) * γ + res (π ^ (p * m - L)) * γ ^ p`, where `γ` is the coordinate of `w`
at level `m`. This is the computation in the proof of Milnor's Lemma A.4.
-/

noncomputable section

namespace Langlands.KTheory.MooreSymbol

open ValuativeRel Langlands.ClassFieldTheory.Local
open scoped WithZero

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "ν" => discreteLocalValuation F

/-- A unit whose distance to one, divided by `π ^ n`, is integral lies in `U_n`. -/
theorem mem_unitLevel_of_valuation_div_le {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ}
    (hn : 1 ≤ n) {x : Fˣ} (h : ν (((x : F) - 1) / (π : F) ^ n) ≤ 1) : x ∈ unitLevel F n := by
  rw [mem_unitLevel_iff_of_pos hn]
  have hπn : ((π : F) ^ n) ≠ 0 := pow_ne_zero _ π.ne_zero
  have hx : (x : F) - 1 = (((x : F) - 1) / (π : F) ^ n) * (π : F) ^ n := by field_simp
  rw [hx, map_mul, valuation_uniformizer_pow hπ]
  calc _ ≤ 1 * WithZero.exp (-(n : ℤ)) := by gcongr
    _ = _ := one_mul _

/-- The graded `p`-th power formula. -/
theorem pow_prime_mem_unitLevel_and_grade {p : ℕ} (hp : p.Prime) {π : Fˣ}
    (hπ : IsUniformizer F π) {m L : ℕ} (hm : 1 ≤ m) (hmL : m ≤ L) (hLp : L ≤ p * m)
    (hpv : ν (p : F) ≤ WithZero.exp (-((L - m : ℕ) : ℤ))) {w : Fˣ}
    (hw : w ∈ unitLevel F m) :
    w ^ p ∈ unitLevel F L ∧
      grade F π L (w ^ p) = fieldResidue F ((p : F) / (π : F) ^ (L - m)) * grade F π m w +
        fieldResidue F ((π : F) ^ (p * m - L)) * grade F π m w ^ p := by
  have hπ0 : (π : F) ≠ 0 := π.ne_zero
  set a : F := ((w : F) - 1) / (π : F) ^ m with ha_def
  have ha : ν a ≤ 1 := valuation_div_pow_le hπ hw.2
  set x : F := (π : F) ^ m * a with hx_def
  have hwx : (w : F) = 1 + x := by
    rw [hx_def, ha_def, mul_div_cancel₀ _ (pow_ne_zero _ hπ0)]
    ring
  have hxv : ν x ≤ WithZero.exp (-(m : ℤ)) := by
    rw [hx_def, map_mul, valuation_uniformizer_pow hπ]
    calc _ ≤ WithZero.exp (-(m : ℤ)) * 1 := by gcongr
      _ = _ := mul_one _
  have hexp : WithZero.exp (-(m : ℤ)) ≤ 1 := WithZero.exp_le_one_iff.mpr (by omega)
  set R : F := (1 + x) ^ p - (1 + (p : F) * x + x ^ p) with hR_def
  have hR : ν R ≤ WithZero.exp (-((L - m : ℕ) : ℤ)) * WithZero.exp (-(m : ℤ)) ^ 2 :=
    valuation_add_pow_prime_sub_le ν hp hxv hexp hpv
  have hπL : (π : F) ^ L ≠ 0 := pow_ne_zero _ hπ0
  have h1 : (π : F) ^ L = (π : F) ^ (L - m) * (π : F) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmL]
  have h2 : (π : F) ^ (p * m) = (π : F) ^ (p * m - L) * (π : F) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hLp]
  have hkey : (((w ^ p : Fˣ) : F) - 1) / (π : F) ^ L =
      ((p : F) / (π : F) ^ (L - m)) * a + (π : F) ^ (p * m - L) * a ^ p +
        R / (π : F) ^ L := by
    rw [div_eq_iff hπL, add_mul, add_mul, div_mul_cancel₀ R hπL, Units.val_pow_eq_pow_val, hwx]
    have e1 : (p : F) / (π : F) ^ (L - m) * a * (π : F) ^ L = (p : F) * x := by
      rw [h1, hx_def]
      field_simp
    have e2 : (π : F) ^ (p * m - L) * a ^ p * (π : F) ^ L = x ^ p := by
      rw [hx_def, mul_pow, ← pow_mul, mul_comm m p, h2]
      ring
    rw [e1, e2, hR_def]
    ring
  have hA : ν ((p : F) / (π : F) ^ (L - m)) ≤ 1 := by
    rw [map_div₀, valuation_uniformizer_pow hπ]
    exact div_le_one_of_le₀ hpv zero_le
  have hB : ν ((π : F) ^ (p * m - L)) ≤ 1 := by
    rw [valuation_uniformizer_pow hπ]
    exact WithZero.exp_le_one_iff.mpr (by omega)
  have hC : ν (R / (π : F) ^ L) < 1 := by
    rw [valuation_div_pow_lt_one_iff hπ]
    refine hR.trans_lt ?_
    rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
    push_cast [Nat.cast_sub hmL, nsmul_eq_mul]
    omega
  have hA' : ν ((p : F) / (π : F) ^ (L - m) * a) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hA ha
  have hB' : ν ((π : F) ^ (p * m - L) * a ^ p) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hB (by rw [map_pow]; exact pow_le_one' ha p)
  have hsum : ν (((p : F) / (π : F) ^ (L - m)) * a + (π : F) ^ (p * m - L) * a ^ p) ≤ 1 :=
    (discreteLocalValuation F).map_add_le hA' hB'
  have hval : ν ((((w ^ p : Fˣ) : F) - 1) / (π : F) ^ L) ≤ 1 := by
    rw [hkey]
    exact (discreteLocalValuation F).map_add_le hsum hC.le
  refine ⟨mem_unitLevel_of_valuation_div_le hπ (hm.trans hmL) hval, ?_⟩
  unfold grade
  rw [hkey, fieldResidue_add hsum hC.le, fieldResidue_of_lt_one hC, add_zero,
    fieldResidue_add hA' hB', fieldResidue_mul hA ha, fieldResidue_mul hB (by rw [map_pow]; exact pow_le_one' ha p),
    fieldResidue_pow ha]

/-- If `p = 0` in `F`, the `p`-th power of `w ∈ U_m` lies in `U_(p * m)` with coordinate the
`p`-th power of the coordinate of `w`. -/
theorem pow_prime_grade_of_natCast_eq_zero {p : ℕ} (hp : p.Prime) (hp0 : (p : F) = 0)
    {π : Fˣ} (hπ : IsUniformizer F π) {m : ℕ} (hm : 1 ≤ m) {w : Fˣ}
    (hw : w ∈ unitLevel F m) :
    w ^ p ∈ unitLevel F (p * m) ∧ grade F π (p * m) (w ^ p) = grade F π m w ^ p := by
  have hmL : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
  obtain ⟨hmem, hgr⟩ := pow_prime_mem_unitLevel_and_grade hp hπ hm hmL le_rfl
    (by rw [hp0, map_zero]; exact zero_le) hw
  refine ⟨hmem, ?_⟩
  rw [hgr, hp0, zero_div, Nat.sub_self, pow_zero, fieldResidue_one,
    fieldResidue_of_lt_one (by rw [map_zero]; exact zero_lt_one)]
  ring

end Langlands.KTheory.MooreSymbol
