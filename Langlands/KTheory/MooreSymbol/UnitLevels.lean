import Langlands.ClassFieldTheory.Local.LocalFieldOrder
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# Principal unit levels of a nonarchimedean local field

For a nonarchimedean local field `F` with normalized valuation `discreteLocalValuation F`,
`unitLevel F n` is the subgroup of units `x` of valuation one with `x - 1` of valuation at most
`exp (-n)`, the group `U_n` of Milnor's *Introduction to Algebraic K-Theory*, Appendix. For a
uniformizer `π`, `grade F π n x` is the residue of `(x - 1) / π ^ n`; on `U_n` with `n ≥ 1` it is
additive, its kernel is `U_(n+1)`, and every residue class occurs.

The file also proves the binomial estimate behind Milnor's Lemma A.4.
-/

noncomputable section

namespace Langlands.KTheory.MooreSymbol

open ValuativeRel Langlands.ClassFieldTheory.Local
open scoped WithZero

universe u

section Binomial

variable {R : Type*} [CommRing R]

/-- Expanding `(1 + a) ^ p` for a prime `p`, the terms of degrees `0`, `1` and `p` cancel, and the
remaining terms are those of degrees `2` through `p - 1`. -/
theorem add_pow_prime_sub_eq {p : ℕ} (hp : p.Prime) (a : R) :
    (1 + a) ^ p - (1 + (p : R) * a + a ^ p) =
      ∑ j ∈ ((Finset.range p).erase 0).erase 1, a ^ j * (p.choose j : R) := by
  let f : ℕ → R := fun j => a ^ j * (p.choose j : R)
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have h1 : 1 ∈ (Finset.range p).erase 0 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr hp.one_lt⟩
  rw [add_comm (1 : R) a, add_pow, Finset.sum_range_succ]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
  change (∑ j ∈ Finset.range p, f j) + a ^ p - (1 + (p : R) * a + a ^ p) = _
  rw [← Finset.sum_erase_add _ f h0, ← Finset.sum_erase_add _ f h1]
  simp only [f, pow_one, pow_zero, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  ring

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation R Γ₀)

theorem valuation_natCast_le_one (m : ℕ) : w (m : R) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    exact w.map_add_le ih w.map_one.le

/-- The intermediate binomial terms of `(1 + a) ^ p` are divisible by `p` and have degree at
least two. -/
theorem valuation_add_pow_prime_sub_le {p : ℕ} (hp : p.Prime) {a : R} {g h : Γ₀}
    (ha : w a ≤ g) (hg : g ≤ 1) (hpv : w (p : R) ≤ h) :
    w ((1 + a) ^ p - (1 + (p : R) * a + a ^ p)) ≤ h * g ^ 2 := by
  rw [add_pow_prime_sub_eq hp]
  apply w.map_sum_le
  intro j hj
  obtain ⟨hj1, hj0, hjp⟩ := Finset.mem_erase.mp hj |>.imp_right Finset.mem_erase.mp
  have hjp : j < p := Finset.mem_range.mp hjp
  obtain ⟨c, hc⟩ := hp.dvd_choose_self hj0 hjp
  rw [hc, Nat.cast_mul, map_mul, map_mul, map_pow, mul_comm (h : Γ₀)]
  have hpow : w a ^ j ≤ g ^ 2 :=
    (pow_le_pow_left₀ zero_le ha j).trans (pow_le_pow_of_le_one zero_le hg (by omega))
  calc w a ^ j * (w (p : R) * w (c : R)) ≤ g ^ 2 * (h * 1) := by
        gcongr
        exact valuation_natCast_le_one w c
    _ = g ^ 2 * h := by rw [mul_one]

end Binomial

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "ν" => discreteLocalValuation F

section Residue

theorem mem_integer_iff_discrete (c : F) : c ∈ 𝒪[F] ↔ ν c ≤ 1 :=
  (Valuation.vle_one_iff (valuation F)).symm.trans (Valuation.vle_one_iff ν)

theorem lt_one_iff_discrete (c : F) : valuation F c < 1 ↔ ν c < 1 := by
  rw [← not_le, ← not_le, ← Valuation.one_vle_iff (valuation F),
    ← Valuation.one_vle_iff ν]

/-- The residue of an element of valuation at most one, and zero otherwise. -/
def fieldResidue (c : F) : 𝓀[F] := by
  classical
  exact if h : c ∈ 𝒪[F] then IsLocalRing.residue 𝒪[F] ⟨c, h⟩ else 0

variable {F}

theorem fieldResidue_of_mem {c : F} (h : c ∈ 𝒪[F]) :
    fieldResidue F c = IsLocalRing.residue 𝒪[F] ⟨c, h⟩ := by
  classical
  simp [fieldResidue, h]

theorem fieldResidue_coe (c : 𝒪[F]) : fieldResidue F (c : F) = IsLocalRing.residue 𝒪[F] c :=
  fieldResidue_of_mem c.2

theorem fieldResidue_add {a b : F} (ha : ν a ≤ 1) (hb : ν b ≤ 1) :
    fieldResidue F (a + b) = fieldResidue F a + fieldResidue F b := by
  have ha' := (mem_integer_iff_discrete F a).mpr ha
  have hb' := (mem_integer_iff_discrete F b).mpr hb
  have hab' := (mem_integer_iff_discrete F (a + b)).mpr
    ((discreteLocalValuation F).map_add_le ha hb)
  rw [fieldResidue_of_mem ha', fieldResidue_of_mem hb', fieldResidue_of_mem hab', ← map_add]
  rfl

theorem fieldResidue_mul {a b : F} (ha : ν a ≤ 1) (hb : ν b ≤ 1) :
    fieldResidue F (a * b) = fieldResidue F a * fieldResidue F b := by
  have ha' := (mem_integer_iff_discrete F a).mpr ha
  have hb' := (mem_integer_iff_discrete F b).mpr hb
  have hab' := (mem_integer_iff_discrete F (a * b)).mpr
    (by rw [map_mul]; exact mul_le_one' ha hb)
  rw [fieldResidue_of_mem ha', fieldResidue_of_mem hb', fieldResidue_of_mem hab', ← map_mul]
  rfl

theorem fieldResidue_pow {a : F} (ha : ν a ≤ 1) (m : ℕ) :
    fieldResidue F (a ^ m) = fieldResidue F a ^ m := by
  have ha' := (mem_integer_iff_discrete F a).mpr ha
  have ham' := (mem_integer_iff_discrete F (a ^ m)).mpr (by rw [map_pow]; exact pow_le_one' ha m)
  rw [fieldResidue_of_mem ha', fieldResidue_of_mem ham', ← map_pow]
  rfl

theorem fieldResidue_one : fieldResidue F (1 : F) = 1 := by
  rw [fieldResidue_of_mem (one_mem _)]
  exact map_one _

theorem fieldResidue_natCast (m : ℕ) : fieldResidue F (m : F) = m := by
  rw [fieldResidue_of_mem (natCast_mem _ m)]
  exact map_natCast _ m

theorem fieldResidue_neg {a : F} (ha : ν a ≤ 1) : fieldResidue F (-a) = -fieldResidue F a := by
  have ha' := (mem_integer_iff_discrete F a).mpr ha
  rw [fieldResidue_of_mem ha', fieldResidue_of_mem (neg_mem ha'), ← map_neg]
  rfl

theorem fieldResidue_sub {a b : F} (ha : ν a ≤ 1) (hb : ν b ≤ 1) :
    fieldResidue F (a - b) = fieldResidue F a - fieldResidue F b := by
  rw [sub_eq_add_neg, fieldResidue_add ha (by rwa [Valuation.map_neg]), fieldResidue_neg hb,
    ← sub_eq_add_neg]

theorem fieldResidue_eq_zero_iff {a : F} (ha : ν a ≤ 1) : fieldResidue F a = 0 ↔ ν a < 1 := by
  have ha' := (mem_integer_iff_discrete F a).mpr ha
  rw [fieldResidue_of_mem ha', IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
  exact lt_one_iff_discrete F a

theorem fieldResidue_of_lt_one {a : F} (ha : ν a < 1) : fieldResidue F a = 0 :=
  (fieldResidue_eq_zero_iff ha.le).mpr ha

theorem fieldResidue_surjective (x : 𝓀[F]) : ∃ c : F, ν c ≤ 1 ∧ fieldResidue F c = x := by
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
  exact ⟨c, (mem_integer_iff_discrete F c).mp c.2, fieldResidue_coe c⟩

theorem fieldResidue_ne_zero_iff {a : F} (ha : ν a ≤ 1) : fieldResidue F a ≠ 0 ↔ ν a = 1 := by
  rw [ne_eq, fieldResidue_eq_zero_iff ha, not_lt]
  exact ⟨fun h => le_antisymm ha h, fun h => h.ge⟩

end Residue

section Levels

/-- The subgroup `U_n` of units of valuation one congruent to one modulo the `n`-th power of the
maximal ideal. For `n = 0` it is the group of integral units. -/
def unitLevel (n : ℕ) : Subgroup Fˣ where
  carrier := {x | ν (x : F) = 1 ∧ ν ((x : F) - 1) ≤ WithZero.exp (-(n : ℤ))}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx1⟩ ⟨hy, hy1⟩
    refine ⟨by rw [Units.val_mul, map_mul, hx, hy, one_mul], ?_⟩
    rw [Units.val_mul, show (x : F) * y - 1 = x * (y - 1) + (x - 1) by ring]
    refine (discreteLocalValuation F).map_add_le ?_ hx1
    rwa [map_mul, hx, one_mul]
  inv_mem' := by
    rintro x ⟨hx, hx1⟩
    have hx0 : (x : F) ≠ 0 := x.ne_zero
    refine ⟨by rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one], ?_⟩
    rw [Units.val_inv_eq_inv_val, show (x : F)⁻¹ - 1 = (x : F)⁻¹ * (1 - x) by
      field_simp, map_mul, map_inv₀, hx, inv_one, one_mul, Valuation.map_sub_swap]
    exact hx1

variable {F}

theorem mem_unitLevel_iff {n : ℕ} {x : Fˣ} :
    x ∈ unitLevel F n ↔ ν (x : F) = 1 ∧ ν ((x : F) - 1) ≤ WithZero.exp (-(n : ℤ)) :=
  Iff.rfl

theorem mem_unitLevel_iff_of_pos {n : ℕ} (hn : 1 ≤ n) {x : Fˣ} :
    x ∈ unitLevel F n ↔ ν ((x : F) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hlt : ν ((x : F) - 1) < 1 :=
    h.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
  have := Valuation.map_one_add_of_lt ν hlt
  rwa [add_sub_cancel] at this

theorem unitLevel_antitone {m n : ℕ} (h : m ≤ n) : unitLevel F n ≤ unitLevel F m := by
  rintro x ⟨hx, hx1⟩
  exact ⟨hx, hx1.trans (WithZero.exp_le_exp.mpr (by omega))⟩

theorem valuation_eq_one_of_mem_unitLevel {n : ℕ} {x : Fˣ} (hx : x ∈ unitLevel F n) :
    ν (x : F) = 1 :=
  hx.1

theorem pow_mem_unitLevel {n : ℕ} {x : Fˣ} (hx : x ∈ unitLevel F n) (m : ℕ) :
    x ^ m ∈ unitLevel F n :=
  (unitLevel F n).pow_mem hx m

end Levels

section Uniformizer

/-- A uniformizer of `F`, as a unit, is an element of normalized valuation `exp (-1)`. -/
def IsUniformizer (π : Fˣ) : Prop := ν (π : F) = WithZero.exp (-1)

variable {F}

theorem valuation_uniformizer_pow {π : Fˣ} (hπ : IsUniformizer F π) (n : ℕ) :
    ν ((π : F) ^ n) = WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, hπ, ← WithZero.exp_nsmul, smul_neg, nsmul_eq_mul, mul_one]

theorem isUniformizer_localUniformizer : IsUniformizer F (localUniformizer F) := by
  unfold IsUniformizer
  rw [discreteLocalValuation_of_unit, normalizedUnitOrder_localUniformizer]

/-- Values of nonzero elements are exponentials of integers, so strict inequality with a
level gives the next level. -/
theorem le_exp_of_lt_exp {c : F} {n : ℤ} (h : ν c < WithZero.exp (-n)) :
    ν c ≤ WithZero.exp (-(n + 1)) := by
  by_cases hc : c = 0
  · rw [hc, map_zero]
    exact zero_le
  · have hne : ν c ≠ 0 := (Valuation.ne_zero_iff ν).mpr hc
    rw [← WithZero.exp_log hne] at h ⊢
    rw [WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

theorem valuation_div_pow_le {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} {c : F}
    (hc : ν c ≤ WithZero.exp (-(n : ℤ))) : ν (c / (π : F) ^ n) ≤ 1 := by
  rw [map_div₀, valuation_uniformizer_pow hπ]
  exact div_le_one_of_le₀ hc zero_le

theorem valuation_div_pow_lt_one_iff {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} {c : F} :
    ν (c / (π : F) ^ n) < 1 ↔ ν c < WithZero.exp (-(n : ℤ)) := by
  rw [map_div₀, valuation_uniformizer_pow hπ, div_lt_one₀ (WithZero.exp_pos)]

variable (F) in
/-- The residue of `(x - 1) / π ^ n`, the coordinate of `x` on the `n`-th graded piece. -/
def grade (π : Fˣ) (n : ℕ) (x : Fˣ) : 𝓀[F] :=
  fieldResidue F (((x : F) - 1) / (π : F) ^ n)

theorem grade_eq_zero_iff {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} {x : Fˣ}
    (hx : x ∈ unitLevel F n) : grade F π n x = 0 ↔ x ∈ unitLevel F (n + 1) := by
  unfold grade
  rw [fieldResidue_eq_zero_iff (valuation_div_pow_le hπ hx.2),
    valuation_div_pow_lt_one_iff hπ]
  constructor
  · intro h
    refine ⟨hx.1, ?_⟩
    have := le_exp_of_lt_exp h
    simpa [Nat.cast_add, Nat.cast_one] using this
  · intro h
    refine h.2.trans_lt (WithZero.exp_lt_exp.mpr ?_)
    push_cast
    omega

theorem grade_one (π : Fˣ) (n : ℕ) : grade F π n 1 = 0 := by
  unfold grade
  rw [Units.val_one, sub_self, zero_div]
  exact fieldResidue_of_lt_one (by rw [map_zero]; exact zero_lt_one)

theorem grade_mul {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) {x y : Fˣ}
    (hx : x ∈ unitLevel F n) (hy : y ∈ unitLevel F n) :
    grade F π n (x * y) = grade F π n x + grade F π n y := by
  unfold grade
  have hxv := valuation_div_pow_le hπ hx.2
  have hyv := valuation_div_pow_le hπ hy.2
  have hsplit : ((x * y : Fˣ) : F) - 1 =
      ((x : F) - 1) + ((y : F) - 1) + ((x : F) - 1) * ((y : F) - 1) := by
    rw [Units.val_mul]; ring
  have hcross : ν ((((x : F) - 1) * ((y : F) - 1)) / (π : F) ^ n) < 1 := by
    rw [mul_div_assoc, map_mul]
    have hlt : ν ((x : F) - 1) < 1 :=
      hx.2.trans_lt (WithZero.exp_lt_one_iff.mpr (by omega))
    calc ν ((x : F) - 1) * ν (((y : F) - 1) / (π : F) ^ n)
        ≤ ν ((x : F) - 1) * 1 := by gcongr
      _ < 1 := by rwa [mul_one]
  rw [hsplit, add_div, add_div,
    fieldResidue_add ((discreteLocalValuation F).map_add_le hxv hyv) hcross.le,
    fieldResidue_of_lt_one hcross, add_zero, fieldResidue_add hxv hyv]

theorem grade_pow {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) {x : Fˣ}
    (hx : x ∈ unitLevel F n) (m : ℕ) : grade F π n (x ^ m) = m * grade F π n x := by
  induction m with
  | zero => simp [grade_one]
  | succ m ih =>
    rw [pow_succ, grade_mul hπ hn (pow_mem_unitLevel hx m) hx, ih]
    push_cast
    ring

theorem grade_inv {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) {x : Fˣ}
    (hx : x ∈ unitLevel F n) : grade F π n x⁻¹ = -grade F π n x := by
  have h := grade_mul hπ hn hx ((unitLevel F n).inv_mem hx)
  rw [mul_inv_cancel, grade_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem grade_div {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) {x y : Fˣ}
    (hx : x ∈ unitLevel F n) (hy : y ∈ unitLevel F n) :
    grade F π n (x / y) = grade F π n x - grade F π n y := by
  rw [div_eq_mul_inv, grade_mul hπ hn hx ((unitLevel F n).inv_mem hy), grade_inv hπ hn hy,
    sub_eq_add_neg]

/-- Two elements of `U_n` with the same graded coordinate agree modulo `U_(n+1)`. -/
theorem div_mem_unitLevel_succ_of_grade_eq {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ}
    (hn : 1 ≤ n) {x y : Fˣ} (hx : x ∈ unitLevel F n) (hy : y ∈ unitLevel F n)
    (h : grade F π n x = grade F π n y) : x / y ∈ unitLevel F (n + 1) := by
  rw [← grade_eq_zero_iff hπ (div_mem hx hy), grade_div hπ hn hx hy, h, sub_self]

/-- The unit `1 + π ^ n * c` for `n ≥ 1` and an integral `c`. -/
def oneAddUnit {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) (c : F) (hc : ν c ≤ 1) :
    Fˣ :=
  Units.mk0 (1 + (π : F) ^ n * c) (by
    intro h
    have hlt : ν ((π : F) ^ n * c) < 1 := by
      rw [map_mul, valuation_uniformizer_pow hπ]
      calc WithZero.exp (-(n : ℤ)) * ν c ≤ WithZero.exp (-(n : ℤ)) * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact WithZero.exp_lt_one_iff.mpr (by omega)
    have := Valuation.map_one_add_of_lt ν hlt
    rw [h, map_zero] at this
    exact zero_ne_one this)

theorem oneAddUnit_coe {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) (c : F)
    (hc : ν c ≤ 1) : (oneAddUnit hπ hn c hc : F) = 1 + (π : F) ^ n * c :=
  rfl

theorem oneAddUnit_mem {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) (c : F)
    (hc : ν c ≤ 1) : oneAddUnit hπ hn c hc ∈ unitLevel F n := by
  rw [mem_unitLevel_iff_of_pos hn, oneAddUnit_coe, add_sub_cancel_left, map_mul,
    valuation_uniformizer_pow hπ]
  calc WithZero.exp (-(n : ℤ)) * ν c ≤ WithZero.exp (-(n : ℤ)) * 1 := by gcongr
    _ = _ := mul_one _

theorem grade_oneAddUnit {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) (c : F)
    (hc : ν c ≤ 1) : grade F π n (oneAddUnit hπ hn c hc) = fieldResidue F c := by
  unfold grade
  rw [oneAddUnit_coe, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero _ π.ne_zero)]

/-- Every residue class occurs as a graded coordinate on `U_n`. -/
theorem exists_grade_eq {π : Fˣ} (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) (r : 𝓀[F]) :
    ∃ x ∈ unitLevel F n, grade F π n x = r := by
  obtain ⟨c, hc, rfl⟩ := fieldResidue_surjective r
  exact ⟨oneAddUnit hπ hn c hc, oneAddUnit_mem hπ hn c hc, grade_oneAddUnit hπ hn c hc⟩

end Uniformizer

end Langlands.KTheory.MooreSymbol
