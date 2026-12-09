import Langlands.Covering.BrylinskiDeligne.KubotaCover
import Langlands.Covering.KazhdanPatterson.PullbackSplittings

/-! # Kubota's splitting of his cover over the integral points of `SL(2)` -/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KTheory Langlands.KazhdanPatterson
open Langlands.NormalizedTwoCocycle.Extension
open scoped MatrixGroups

attribute [local instance] Langlands.trivialCoefficientAction

universe u v w

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]
  {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]

local notation "χ" => sl2BruhatUnit

/-- The upper unipotent matrix `x(t) = [[1, t], [0, 1]]` of `SL(2, F)`. -/
def sl2UpperUnipotent (t : F) : SL(2, F) :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The Weyl element `w₀ = [[0, 1], [-1, 0]]` of `SL(2, F)`. -/
def sl2WeylElement (F : Type u) [Field F] : SL(2, F) :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

local notation "x" => sl2UpperUnipotent
local notation "w₀" => sl2WeylElement F

section Entries

variable (t : F) (g : SL(2, F))

theorem sl2UpperUnipotent_mul_apply_one_zero : (x t * g) 1 0 = g 1 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp [sl2UpperUnipotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2UpperUnipotent_mul_apply_one_one : (x t * g) 1 1 = g 1 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp [sl2UpperUnipotent, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2WeylElement_mul_apply_one_zero : (w₀ * g) 1 0 = -g 0 0 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp [sl2WeylElement, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2WeylElement_mul_apply_one_one : (w₀ * g) 1 1 = -g 0 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp [sl2WeylElement, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2UpperUnipotent_apply_one_zero : x t 1 0 = 0 := by
  simp [sl2UpperUnipotent]

theorem sl2WeylElement_apply_one_zero : sl2WeylElement F 1 0 = -1 := by
  simp [sl2WeylElement]

theorem sl2_det_eq_one : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rwa [Matrix.det_fin_two] at h

/-- The fourth power of the Weyl element is the identity. -/
theorem sl2WeylElement_pow_four : w₀ * (w₀ * (w₀ * w₀)) = (1 : SL(2, F)) := by
  apply Matrix.SpecialLinearGroup.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  simp only [sl2WeylElement, Matrix.SpecialLinearGroup.coe_mk, Matrix.mul_fin_two,
    Matrix.one_fin_two]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- A matrix of `SL(2, F)` with nonzero lower-left entry `c` is
`x(a/c) x(-c⁻¹) w₀ x(-c) w₀³ x(-c⁻¹) x(d/c)`. -/
theorem sl2_eq_of_ne_zero (hc : g 1 0 ≠ 0) :
    g = x (g 0 0 / g 1 0) * x (-(g 1 0)⁻¹) * (w₀ * x (-g 1 0) * (w₀ * (w₀ * w₀))) *
      x (-(g 1 0)⁻¹) * x (g 1 1 / g 1 0) := by
  have hdet := sl2_det_eq_one g
  apply Matrix.SpecialLinearGroup.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp only [sl2WeylElement, sl2UpperUnipotent, Matrix.SpecialLinearGroup.coe_mk,
    Matrix.mul_fin_two]
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
    first | ring1 | linear_combination hdet | linear_combination -hdet

end Entries

theorem sl2BruhatUnit_congr {g h : SL(2, F)} (h10 : g 1 0 = h 1 0) (h11 : g 1 1 = h 1 1) :
    χ g = χ h := by
  by_cases hc : g 1 0 = 0
  · rw [sl2BruhatUnit_of_eq_zero g hc, sl2BruhatUnit_of_eq_zero h (h10 ▸ hc)]
    ext
    simp [h11]
  · rw [sl2BruhatUnit_of_ne_zero g hc, sl2BruhatUnit_of_ne_zero h (h10 ▸ hc)]
    ext
    simp [h10]

section Symbol

variable (s : SteinbergSymbol F A)

theorem steinbergSymbol_one_left (b : Fˣ) : s 1 b = 1 := by
  have h := s.map_mul_left 1 1 b
  rw [one_mul] at h
  exact mul_left_cancel (a := s 1 b) (by rw [mul_one]; exact h.symm)

theorem steinbergSymbol_neg_left_self (b : Fˣ) : s (-b) b = 1 := by
  have h := s.neg_self (-b)
  rwa [neg_neg] at h

end Symbol

variable (val : Valuation F Γ₀) (s : SteinbergSymbol F A)

open scoped Classical in
/-- Kubota's correction function on `SL(2, F)`: the symbol `s(c, d)` of the lower row `(c, d)`
when the lower-left entry `c` is nonzero of valuation less than one (and `d ≠ 0`), and `1`
otherwise. -/
def kubotaIntegralCorrection (g : SL(2, F)) : A :=
  if h : val (g 1 0) < 1 ∧ g 1 0 ≠ 0 ∧ g 1 1 ≠ 0 then
    s (Units.mk0 (g 1 0) h.2.1) (Units.mk0 (g 1 1) h.2.2)
  else 1

local notation "κ" => kubotaIntegralCorrection val s

theorem kubotaIntegralCorrection_of_lt {g : SL(2, F)} (h1 : val (g 1 0) < 1) (h0 : g 1 0 ≠ 0)
    (h11 : g 1 1 ≠ 0) : κ g = s (Units.mk0 (g 1 0) h0) (Units.mk0 (g 1 1) h11) := by
  rw [kubotaIntegralCorrection]
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h0, h11⟩ h

theorem kubotaIntegralCorrection_of_not {g : SL(2, F)}
    (h : ¬(val (g 1 0) < 1 ∧ g 1 0 ≠ 0 ∧ g 1 1 ≠ 0)) : κ g = 1 := by
  rw [kubotaIntegralCorrection]
  split_ifs with h'
  · exact absurd h' h
  · rfl

theorem kubotaIntegralCorrection_of_not_lt {g : SL(2, F)} (h : ¬val (g 1 0) < 1) : κ g = 1 :=
  kubotaIntegralCorrection_of_not val s (fun h' => h h'.1)

theorem kubotaIntegralCorrection_of_eq_zero {g : SL(2, F)} (h : g 1 0 = 0) : κ g = 1 :=
  kubotaIntegralCorrection_of_not val s (fun h' => h'.2.1 h)

theorem kubotaIntegralCorrection_congr {g h : SL(2, F)} (h10 : g 1 0 = h 1 0)
    (h11 : g 1 1 = h 1 1) : κ g = κ h := by
  by_cases hg : val (g 1 0) < 1 ∧ g 1 0 ≠ 0 ∧ g 1 1 ≠ 0
  · have hh : val (h 1 0) < 1 ∧ h 1 0 ≠ 0 ∧ h 1 1 ≠ 0 := by rwa [← h10, ← h11]
    have e0 : Units.mk0 (g 1 0) hg.2.1 = Units.mk0 (h 1 0) hh.2.1 := Units.ext h10
    have e1 : Units.mk0 (g 1 1) hg.2.2 = Units.mk0 (h 1 1) hh.2.2 := Units.ext h11
    rw [kubotaIntegralCorrection_of_lt val s hg.1 hg.2.1 hg.2.2,
      kubotaIntegralCorrection_of_lt val s hh.1 hh.2.1 hh.2.2, e0, e1]
  · have hh : ¬(val (h 1 0) < 1 ∧ h 1 0 ≠ 0 ∧ h 1 1 ≠ 0) := by rwa [← h10, ← h11]
    rw [kubotaIntegralCorrection_of_not val s hg, kubotaIntegralCorrection_of_not val s hh]

theorem val_eq_one_of_mul_eq_one {a b : F} (ha : val a ≤ 1) (hb : val b ≤ 1)
    (h : val (a * b) = 1) : val a = 1 ∧ val b = 1 := by
  rw [map_mul] at h
  refine ⟨le_antisymm ha ?_, le_antisymm hb ?_⟩
  · calc (1 : Γ₀) = val a * val b := h.symm
      _ ≤ val a := mul_le_of_le_one_right' hb
  · calc (1 : Γ₀) = val a * val b := h.symm
      _ ≤ val b := mul_le_of_le_one_left' ha

theorem sl2_integral_mul {g h : SL(2, F)} (hg : ∀ i j, val (g i j) ≤ 1)
    (hh : ∀ i j, val (h i j) ≤ 1) : ∀ i j, val ((g * h) i j) ≤ 1 := by
  intro i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  exact val.map_add_le (by rw [map_mul]; exact mul_le_one' (hg i 0) (hh 0 j))
    (by rw [map_mul]; exact mul_le_one' (hg i 1) (hh 1 j))

/-- Kubota's correction function transforms the factor set under left multiplication by `x(t)`. -/
theorem kubotaIntegralCorrection_upper_mul (t : F) (g : SL(2, F)) :
    κ (x t * g) = κ (x t) * κ g * kubotaFactor s (x t) g := by
  have h10 := sl2UpperUnipotent_mul_apply_one_zero t g
  have h11 := sl2UpperUnipotent_mul_apply_one_one t g
  have hx : χ (x t) = 1 := by
    rw [sl2BruhatUnit_of_eq_zero _ (sl2UpperUnipotent_apply_one_zero t)]
    ext
    simp [sl2UpperUnipotent]
  rw [kubotaIntegralCorrection_congr val s h10 h11,
    kubotaIntegralCorrection_of_eq_zero val s (sl2UpperUnipotent_apply_one_zero t),
    kubotaFactor_apply, hx, sl2BruhatUnit_congr h10 h11, steinbergSymbol_one_left, inv_one,
    one_mul, one_mul, one_mul, steinbergSymbol_neg_left_self, mul_one]

variable {val s}

/-- Kubota's correction function transforms the factor set under left multiplication by `w₀`, on
integral matrices, when the symbol is trivial on pairs of units and on principal units in the
first argument. -/
theorem kubotaIntegralCorrection_weyl_mul
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1)
    {g : SL(2, F)} (hg : ∀ i j, val (g i j) ≤ 1) :
    κ (w₀ * g) = κ w₀ * κ g * kubotaFactor s w₀ g := by
  have hdet := sl2_det_eq_one g
  have e10 := sl2WeylElement_mul_apply_one_zero g
  have e11 := sl2WeylElement_mul_apply_one_one g
  have hw10 := sl2WeylElement_apply_one_zero (F := F)
  have hχw : χ w₀ = -1 := by
    rw [sl2BruhatUnit_of_ne_zero _ (by rw [hw10]; exact neg_ne_zero.mpr one_ne_zero)]
    ext
    simp [hw10]
  have hκw : κ w₀ = 1 :=
    kubotaIntegralCorrection_of_not_lt val s (by rw [hw10, Valuation.map_neg, map_one]; exact lt_irrefl 1)
  have hneg (y : Fˣ) : -((-1 : Fˣ)⁻¹ * y) = y := by simp
  have hv1 : val ((-1 : Fˣ) : F) = 1 := by simp
  rw [hκw, one_mul, kubotaFactor_apply, hχw, hneg]
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · -- the lower-left entry vanishes
    have had : g 0 0 * g 1 1 = 1 := by rw [hc, mul_zero, sub_zero] at hdet; exact hdet
    obtain ⟨hva, hvd⟩ := val_eq_one_of_mul_eq_one val (hg 0 0) (hg 1 1) (by rw [had, map_one])
    have ha0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hne : (w₀ * g) 1 0 ≠ 0 := by rw [e10]; exact neg_ne_zero.mpr ha0
    rw [kubotaIntegralCorrection_of_eq_zero val s hc,
      kubotaIntegralCorrection_of_not_lt val s (by rw [e10, Valuation.map_neg, hva]; exact lt_irrefl 1),
      sl2BruhatUnit_of_eq_zero g hc, sl2BruhatUnit_of_ne_zero _ hne,
      hU _ _ hv1 (by simpa using hvd), hU _ _ (by simpa using hvd) (by simp [e10, hva])]
    simp
  rcases lt_or_eq_of_le (hg 1 0) with hcv | hcv
  · -- the lower-left entry is a nonzero element of the maximal ideal
    have hbc : val (g 0 1 * g 1 0) < 1 := by
      refine lt_of_le_of_lt ?_ hcv
      rw [map_mul]
      simpa using mul_le_mul_left (hg 0 1) (val (g 1 0))
    have had : val (g 0 0 * g 1 1) = 1 := by
      rw [show g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 by linear_combination hdet]
      exact Valuation.map_one_add_of_lt val hbc
    obtain ⟨hva, hvd⟩ := val_eq_one_of_mul_eq_one val (hg 0 0) (hg 1 1) had
    have ha0 : g 0 0 ≠ 0 := by intro h; rw [h, map_zero] at hva; exact zero_ne_one hva
    have hd0 : g 1 1 ≠ 0 := by intro h; rw [h, map_zero] at hvd; exact zero_ne_one hvd
    have hne : (w₀ * g) 1 0 ≠ 0 := by rw [e10]; exact neg_ne_zero.mpr ha0
    rw [kubotaIntegralCorrection_of_lt val s hcv hc hd0,
      kubotaIntegralCorrection_of_not_lt val s (by rw [e10, Valuation.map_neg, hva]; exact lt_irrefl 1),
      sl2BruhatUnit_of_ne_zero g hc, sl2BruhatUnit_of_ne_zero _ hne]
    set C := Units.mk0 (g 1 0) hc
    have hA : Units.mk0 ((w₀ * g) 1 0) hne = -1 * Units.mk0 (g 0 0) ha0 :=
      Units.ext (by simp [e10])
    have hAD : Units.mk0 (g 0 0) ha0 * Units.mk0 (g 1 1) hd0 =
        Units.mk0 (g 0 0 * g 1 1) (mul_ne_zero ha0 hd0) := Units.ext (by simp)
    have hPad : s (Units.mk0 (g 0 0 * g 1 1) (mul_ne_zero ha0 hd0)) C = 1 :=
      hP _ _ (by simpa [show g 0 0 * g 1 1 - 1 = g 0 1 * g 1 0 by linear_combination hdet] using hbc)
    have key : s C (Units.mk0 (g 0 0) ha0) * s C (Units.mk0 (g 1 1) hd0) = 1 := by
      rw [← s.map_mul_right, hAD, s.swap (Units.mk0 _ _) C, hPad, inv_one]
    have hswap := s.mul_swap (-1) C
    rw [hA, s.map_mul_right, ← mul_assoc (s (-1) C), hswap, one_mul, mul_comm]
    exact key.symm
  · -- the lower-left entry is a unit
    have hcκ : κ g = 1 := kubotaIntegralCorrection_of_not_lt val s (by rw [hcv]; exact lt_irrefl 1)
    have hvC : val ((Units.mk0 (g 1 0) hc : Fˣ) : F) = 1 := by simpa using hcv
    rw [hcκ, one_mul, sl2BruhatUnit_of_ne_zero g hc, hU _ _ hv1 hvC, one_mul]
    rcases eq_or_ne (g 0 0) 0 with ha | ha
    · have hbc : g 0 1 * g 1 0 = -1 := by rw [ha, zero_mul, zero_sub] at hdet; linear_combination -hdet
      obtain ⟨hvb, -⟩ := val_eq_one_of_mul_eq_one val (hg 0 1) (hg 1 0)
        (by rw [hbc, Valuation.map_neg, map_one])
      have hw0 : (w₀ * g) 1 0 = 0 := by rw [e10, ha, neg_zero]
      rw [kubotaIntegralCorrection_of_eq_zero val s hw0, sl2BruhatUnit_of_eq_zero _ hw0,
        hU _ _ hvC (by simp [e11, hvb])]
    have hne : (w₀ * g) 1 0 ≠ 0 := by rw [e10]; exact neg_ne_zero.mpr ha
    rcases lt_or_eq_of_le (hg 0 0) with hav | hav
    · have had : val (g 0 0 * g 1 1) < 1 := by
        refine lt_of_le_of_lt ?_ hav
        rw [map_mul]
        simpa using mul_le_mul_right (hg 1 1) (val (g 0 0))
      have hbc' : val (g 0 1 * g 1 0) = 1 := by
        rw [show g 0 1 * g 1 0 = -1 + g 0 0 * g 1 1 by linear_combination -hdet, ← neg_neg (g 0 0 * g 1 1), ← neg_add, Valuation.map_neg]
        exact Valuation.map_one_add_of_lt val (by rwa [Valuation.map_neg])
      obtain ⟨hvb, -⟩ := val_eq_one_of_mul_eq_one val (hg 0 1) (hg 1 0) hbc'
      have hb0 : g 0 1 ≠ 0 := by intro h; rw [h, map_zero] at hvb; exact zero_ne_one hvb
      have hne' : (w₀ * g) 1 1 ≠ 0 := by rw [e11]; exact neg_ne_zero.mpr hb0
      rw [kubotaIntegralCorrection_of_lt val s (by rwa [e10, Valuation.map_neg]) hne hne',
        sl2BruhatUnit_of_ne_zero _ hne]
      set A' := Units.mk0 ((w₀ * g) 1 0) hne
      set B' := Units.mk0 ((w₀ * g) 1 1) hne'
      set C := Units.mk0 (g 1 0) hc
      have hBC : val (((B' * C : Fˣ) : F) - 1) < 1 := by
        have : ((B' * C : Fˣ) : F) - 1 = -(g 0 0 * g 1 1) := by
          simp only [B', C, Units.val_mul, Units.val_mk0, e11]
          linear_combination hdet
        rwa [this, Valuation.map_neg]
      have h1 : s A' (B' * C) = 1 := by rw [s.swap, hP _ _ hBC, inv_one]
      rw [s.map_mul_right] at h1
      rw [s.swap A' C]
      exact eq_inv_of_mul_eq_one_left h1
    · rw [kubotaIntegralCorrection_of_not_lt val s (by rw [e10, Valuation.map_neg, hav]; exact lt_irrefl 1),
        sl2BruhatUnit_of_ne_zero _ hne, hU _ _ hvC (by simp [e10, hav])]

variable (val s) in
/-- The integral matrices `g` of `SL(2, F)` for which Kubota's correction function satisfies
`κ(g h) = κ(g) κ(h) a(g, h)` for every integral `h`, where `a` is Kubota's factor set. -/
def kubotaIntegralGood : Submonoid (SL(2, F)) where
  carrier := {g | (∀ i j, val (g i j) ≤ 1) ∧ ∀ h : SL(2, F), (∀ i j, val (h i j) ≤ 1) →
    κ (g * h) = κ g * κ h * kubotaFactor s g h}
  one_mem' := by
    refine ⟨fun i j => ?_, fun h _ => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp
    · have h1 : κ (1 : SL(2, F)) = 1 := kubotaIntegralCorrection_of_eq_zero val s (by simp)
      have h2 : kubotaFactor s 1 h = 1 := by
        rw [← kubotaCocycle_apply]
        exact NormalizedTwoCocycle.one_left _ h
      rw [one_mul, h1, h2, one_mul, mul_one]
  mul_mem' := by
    rintro g₁ g₂ ⟨hg₁, H₁⟩ ⟨hg₂, H₂⟩
    refine ⟨sl2_integral_mul val hg₁ hg₂, fun h hh => ?_⟩
    rw [mul_assoc, H₁ _ (sl2_integral_mul val hg₂ hh), H₂ h hh, H₁ g₂ hg₂]
    have hcoc := kubotaFactor_cocycle s g₁ g₂ h
    calc κ g₁ * (κ g₂ * κ h * kubotaFactor s g₂ h) * kubotaFactor s g₁ (g₂ * h)
        = κ g₁ * κ g₂ * κ h * (kubotaFactor s g₁ (g₂ * h) * kubotaFactor s g₂ h) := by ac_rfl
      _ = κ g₁ * κ g₂ * κ h * (kubotaFactor s g₁ g₂ * kubotaFactor s (g₁ * g₂) h) := by
        rw [hcoc]
      _ = κ g₁ * κ g₂ * kubotaFactor s g₁ g₂ * κ h * kubotaFactor s (g₁ * g₂) h := by ac_rfl

theorem sl2UpperUnipotent_mem_kubotaIntegralGood {t : F} (ht : val t ≤ 1) :
    x t ∈ kubotaIntegralGood val s := by
  refine ⟨fun i j => ?_, fun h _ => kubotaIntegralCorrection_upper_mul val s t h⟩
  fin_cases i <;> fin_cases j <;> simp [sl2UpperUnipotent, ht]

theorem sl2WeylElement_mem_kubotaIntegralGood
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1) :
    w₀ ∈ kubotaIntegralGood val s := by
  refine ⟨fun i j => ?_, fun h hh => kubotaIntegralCorrection_weyl_mul hU hP hh⟩
  fin_cases i <;> fin_cases j <;> simp [sl2WeylElement]

theorem mem_kubotaIntegralGood
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1)
    {g : SL(2, F)} (hg : ∀ i j, val (g i j) ≤ 1) : g ∈ kubotaIntegralGood val s := by
  have hw := sl2WeylElement_mem_kubotaIntegralGood hU hP
  have hunit {g : SL(2, F)} (hg : ∀ i j, val (g i j) ≤ 1) (hc : val (g 1 0) = 1) :
      g ∈ kubotaIntegralGood val s := by
    have hc0 : g 1 0 ≠ 0 := by intro h; rw [h, map_zero] at hc; exact zero_ne_one hc
    have hcinv : val (-(g 1 0)⁻¹) ≤ 1 := by rw [Valuation.map_neg, map_inv₀, hc, inv_one]
    have hdiv (a : F) (ha : val a ≤ 1) : val (a / g 1 0) ≤ 1 := by
      rwa [map_div₀, hc, div_one]
    rw [sl2_eq_of_ne_zero g hc0]
    refine mul_mem (mul_mem (mul_mem (mul_mem ?_ ?_) (mul_mem (mul_mem hw ?_) ?_)) ?_) ?_
    · exact sl2UpperUnipotent_mem_kubotaIntegralGood (hdiv _ (hg 0 0))
    · exact sl2UpperUnipotent_mem_kubotaIntegralGood hcinv
    · exact sl2UpperUnipotent_mem_kubotaIntegralGood (by rw [Valuation.map_neg, hc])
    · exact mul_mem hw (mul_mem hw hw)
    · exact sl2UpperUnipotent_mem_kubotaIntegralGood hcinv
    · exact sl2UpperUnipotent_mem_kubotaIntegralGood (hdiv _ (hg 1 1))
  rcases lt_or_eq_of_le (hg 1 0) with hcv | hcv
  · have hbc : val (g 0 1 * g 1 0) < 1 := by
      refine lt_of_le_of_lt ?_ hcv
      rw [map_mul]
      simpa using mul_le_mul_left (hg 0 1) (val (g 1 0))
    have had : val (g 0 0 * g 1 1) = 1 := by
      rw [show g 0 0 * g 1 1 = 1 + g 0 1 * g 1 0 by linear_combination sl2_det_eq_one g]
      exact Valuation.map_one_add_of_lt val hbc
    obtain ⟨hva, -⟩ := val_eq_one_of_mul_eq_one val (hg 0 0) (hg 1 1) had
    have hwg : w₀ * g ∈ kubotaIntegralGood val s :=
      hunit (sl2_integral_mul val hw.1 hg)
        (by rw [sl2WeylElement_mul_apply_one_zero, Valuation.map_neg, hva])
    have hg' : g = (w₀ * (w₀ * w₀)) * (w₀ * g) := by
      rw [← mul_assoc, show w₀ * (w₀ * w₀) * w₀ = w₀ * (w₀ * (w₀ * w₀)) by group,
        sl2WeylElement_pow_four, one_mul]
    rw [hg']
    exact mul_mem (mul_mem hw (mul_mem hw hw)) hwg
  · exact hunit hg hcv

/-- **Kubota's splitting relation.** For a symbol trivial on pairs of units and on principal units
in the first argument, Kubota's correction function and factor set satisfy
`κ(g h) = κ(g) κ(h) a(g, h)` on integral matrices of `SL(2, F)`; that is, there the factor set is
the coboundary `(g, h) ↦ b(g) b(h) b(g h)⁻¹` of the inverse correction `b = κ⁻¹`. -/
theorem kubotaIntegralCorrection_mul
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1)
    {g h : SL(2, F)} (hg : ∀ i j, val (g i j) ≤ 1) (hh : ∀ i j, val (h i j) ≤ 1) :
    κ (g * h) = κ g * κ h * kubotaFactor s g h :=
  (mem_kubotaIntegralGood hU hP hg).2 h hh

theorem integral_of_mem_integralSpecialLinear {O : Subring F} (hO : ∀ y, y ∈ O ↔ val y ≤ 1)
    {g : SL(2, F)} (hg : g ∈ integralSpecialLinear 2 O) : ∀ i j, val (g i j) ≤ 1 := by
  intro i j
  have h := hg.1 i j
  exact (hO _).mp (by simpa using h)

variable (val s) in
/-- **Kubota's splitting** of his cover over the integral points `SL(2, 𝒪)` of the valuation
ring `𝒪 = {y | val y ≤ 1}`: `g ↦ (κ(g), g)`. -/
def kubotaIntegralSplitting {O : Subring F} (hO : ∀ y, y ∈ O ↔ val y ≤ 1)
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1) :
    integralSpecialLinear 2 O →* KubotaCover s where
  toFun g := ⟨κ g.val, g.val⟩
  map_one' := by
    apply NormalizedTwoCocycle.Extension.ext
    · exact kubotaIntegralCorrection_of_eq_zero val s (by simp)
    · rfl
  map_mul' g h := by
    have htriv (k : SL(2, F)) (d : A) : k • d = d := rfl
    apply NormalizedTwoCocycle.Extension.ext
    · simp only [mul_left, htriv, kubotaCocycle_apply]
      exact kubotaIntegralCorrection_mul hU hP (integral_of_mem_integralSpecialLinear hO g.2)
        (integral_of_mem_integralSpecialLinear hO h.2)
    · rfl

@[simp] theorem kubotaIntegralSplitting_right {O : Subring F} (hO : ∀ y, y ∈ O ↔ val y ≤ 1)
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1) (g : integralSpecialLinear 2 O) :
    (kubotaIntegralSplitting val s hO hU hP g).right = g.val :=
  rfl

@[simp] theorem kubotaIntegralSplitting_left {O : Subring F} (hO : ∀ y, y ∈ O ↔ val y ≤ 1)
    (hU : ∀ a b : Fˣ, val (a : F) = 1 → val (b : F) = 1 → s a b = 1)
    (hP : ∀ a b : Fˣ, val ((a : F) - 1) < 1 → s a b = 1) (g : integralSpecialLinear 2 O) :
    (kubotaIntegralSplitting val s hO hU hP g).left = κ g.val :=
  rfl

end Langlands.Covering.BrylinskiDeligne
