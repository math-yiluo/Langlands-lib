import Langlands.Covering.BrylinskiDeligne.SL2SteinbergCocycleStatement
import Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsProof
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The cocycle identity for Matsumoto's factor on `SL₂`

This module proves `SL2SteinbergCocycleStatement`: for a Steinberg cocycle `c` on `Fˣ`
over any field `F`, the factor `c.sl2Factor` satisfies the two-cocycle identity on
`SL(2, F)`. This is Corollary 5.12(a) of H. Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés* (1969), printed p. 31 (PDF p. 32),
which assumes the field infinite. Source `matsumoto-1969-sous-groupes-arithmetiques`,
SHA-256 `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

The proof is a direct computation from the relations (S1)–(S3) and the identities
of Proposition 5.7 (printed pp. 28–29), proved in
`Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsProof`. With the values
`a, b, d, p, q, r` of `sl2BruhatUnit` at `g, h, k, gh, hk, ghk`, the defect of the
identity is `c(S, R t) / c(S, t)` with `R = ad/(pq)`, `S = br/(pq)` and `t = aq/r`.
A case analysis on which of the six matrices are upper triangular shows that
`R = 1`, `S = 1`, `R = -S` or `R + S = 1`, and each case makes the defect trivial.
The module also defines the central two-cocycle `SteinbergCocycle.sl2CentralTwoCocycle`.
-/

open scoped MatrixGroups

namespace Langlands.Covering.BrylinskiDeligne

universe u v

namespace SteinbergCocycle

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]
variable (c : SteinbergCocycle F A)

local macro "abel_mul" : tactic =>
  `(tactic| (apply Additive.ofMul.injective
             simp only [ofMul_mul, ofMul_div, ofMul_inv, ofMul_one, ofMul_pow] <;> abel))

private theorem squareSymbol_swap (x y : Fˣ) :
    c.squareSymbol x y = (c.squareSymbol y x)⁻¹ := by
  rw [c.squareSymbol_apply, c.squareSymbol_apply, c.square_right_eq_div,
    c.square_right_eq_div, inv_div]

private theorem squareSymbol_diag (x : Fˣ) : c.squareSymbol x x = 1 := by
  rw [c.squareSymbol_apply, c.square_right_eq_div, div_self']

private theorem squareSymbol_inv_right (x y : Fˣ) :
    c.squareSymbol x y⁻¹ = (c.squareSymbol x y)⁻¹ :=
  map_inv (MonoidHom.mk' (c.squareSymbol x) (c.squareSymbol.map_mul_right x)) y

private theorem squareSymbol_div_left (x y z : Fˣ) :
    c.squareSymbol (x / y) z = c.squareSymbol x z / c.squareSymbol y z :=
  map_div (MonoidHom.mk' (fun t => c.squareSymbol t z)
    (fun a b => c.squareSymbol.map_mul_left a b z)) x y

private theorem squareSymbol_div_right (x y z : Fˣ) :
    c.squareSymbol x (y / z) = c.squareSymbol x y / c.squareSymbol x z :=
  map_div (MonoidHom.mk' (c.squareSymbol x) (c.squareSymbol.map_mul_right x)) y z

private theorem square_shift_right (x y u : Fˣ) :
    c x (y * u ^ 2) = c x y * c.squareSymbol x u := by
  have h := c.cocycle x y (u ^ 2)
  rw [← c.squareSymbol_apply, ← c.squareSymbol_apply, c.squareSymbol.map_mul_left] at h
  exact mul_right_cancel (by simpa only [← mul_assoc] using h.symm)

private theorem square_shift_left (x y u : Fˣ) :
    c (x * u ^ 2) y = c x y * c.squareSymbol u y := by
  have h := c.cocycle (u ^ 2) x y
  rw [c.square_left_eq_square_right u x, c.square_left_eq_square_right u (x * y),
    ← c.squareSymbol_apply, ← c.squareSymbol_apply, c.squareSymbol.map_mul_right,
    mul_comm (u ^ 2) x] at h
  apply mul_left_cancel (a := c.squareSymbol u x)
  simpa only [mul_assoc, mul_comm (c.squareSymbol u y) (c x y)] using h

private def factorOnUnits (x y z : Fˣ) : A :=
  (c x y)⁻¹ * c z (-(x⁻¹ * y))

private def quotientFactor (x y z : Fˣ) : A :=
  c z (x * y / z) / c x y

private theorem factorOnUnits_eq (x y z : Fˣ) :
    c.factorOnUnits x y z = c.quotientFactor x y z / c.squareSymbol z x := by
  have hunit : -(z * ((x * y / z) * (x⁻¹) ^ 2)) = -(x⁻¹ * y) := by
    congr 1
    abel_mul
  rw [factorOnUnits, ← hunit, ← c.neg_mul_right, c.square_shift_right,
    c.squareSymbol_inv_right, quotientFactor]
  abel_mul

private theorem quotientFactor_defect (a b d p q r : Fˣ) :
    let t₁ := a * b / p
    let t₂ := p * d / r
    let t₃ := b * d / q
    let t₄ := a * q / r
    c.quotientFactor a b p * c.quotientFactor p d r /
        (c.quotientFactor a q r * c.quotientFactor b d q) =
      c t₂ t₁ / c t₄ t₃ * c.squareSymbol t₁ d := by
  dsimp only
  let t₁ := a * b / p
  let t₂ := p * d / r
  let t₃ := b * d / q
  let t₄ := a * q / r
  have hp : p * t₁ = a * b := by dsimp [t₁]; abel_mul
  have hq : q * t₃ = b * d := by dsimp [t₃]; abel_mul
  have hr₁ : r * t₂ = p * d := by dsimp [t₂]; abel_mul
  have hr₂ : r * t₄ = a * q := by dsimp [t₄]; abel_mul
  have ht : t₂ * t₁ = t₄ * t₃ := by dsimp [t₁, t₂, t₃, t₄]; abel_mul
  have h₁ := congrArg Additive.ofMul (c.cocycle a b d)
  have h₂ := congrArg Additive.ofMul (c.cocycle a q t₃)
  have h₃ := congrArg Additive.ofMul (c.cocycle p t₁ d)
  have h₄ := congrArg Additive.ofMul (c.cocycle p d t₁)
  have h₅ := congrArg Additive.ofMul (c.cocycle r t₂ t₁)
  have h₆ := congrArg Additive.ofMul (c.cocycle r t₄ t₃)
  simp only [hp, hq, hr₁, hr₂, ht, mul_comm t₁ d, ofMul_mul]
    at h₁ h₂ h₃ h₄ h₅ h₆
  rw [c.squareSymbol_apply, c.square_right_eq_div]
  apply Additive.ofMul.injective
  simp only [quotientFactor, ofMul_mul, ofMul_div]
  linear_combination (norm := abel) -h₁ + h₂ + h₃ - h₄ + h₅ - h₆

private theorem defect_square_terms (a b d p q r : Fˣ) :
    let R := a * d / (p * q)
    let S := b * r / (p * q)
    let u := p / a
    let t₁ := a * b / p
    let t₄ := a * q / r
    c.squareSymbol R t₄ * c.squareSymbol u t₁ * c.squareSymbol u t₄ *
        c.squareSymbol t₁ d * (c.squareSymbol q b * c.squareSymbol r a /
          (c.squareSymbol p a * c.squareSymbol r p)) =
      (c.squareSymbol R S)⁻¹ := by
  simp only [c.squareSymbol_div_left, c.squareSymbol_div_right,
    c.squareSymbol.map_mul_left, c.squareSymbol.map_mul_right, c.squareSymbol_diag,
    c.squareSymbol_swap d a, c.squareSymbol_swap d b, c.squareSymbol_swap q a,
    c.squareSymbol_swap r a, c.squareSymbol_swap d p, c.squareSymbol_swap q p,
    c.squareSymbol_swap r p]
  abel_mul

private theorem cocycle_ratio (R S t : Fˣ) :
    c R (S * t) / c R t * (c.squareSymbol R S)⁻¹ =
      c S (R * t) / c S t := by
  have h₁ := congrArg Additive.ofMul (c.cocycle R S t)
  have h₂ := congrArg Additive.ofMul (c.cocycle S R t)
  simp only [ofMul_mul, mul_comm S R] at h₁ h₂
  rw [c.squareSymbol_apply, c.square_right_eq_div]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  linear_combination (norm := abel) h₂ - h₁

private theorem factorOnUnits_defect (a b d p q r : Fˣ) :
    let R := a * d / (p * q)
    let S := b * r / (p * q)
    let t := a * q / r
    c.factorOnUnits a b p * c.factorOnUnits p d r /
        (c.factorOnUnits a q r * c.factorOnUnits b d q) =
      c S (R * t) / c S t := by
  dsimp only
  let R := a * d / (p * q)
  let S := b * r / (p * q)
  let u := p / a
  let T := p * d / (a * q)
  let t₁ := a * b / p
  let t₂ := p * d / r
  let t₃ := b * d / q
  let t₄ := a * q / r
  have hT : T = R * u ^ 2 := by dsimp [T, R, u]; abel_mul
  have ht₁ : t₁ = S * t₄ := by dsimp [t₁, S, t₄]; abel_mul
  have ht₂ : t₂ = t₄ * T := by dsimp [t₂, t₄, T]; abel_mul
  have ht₃ : t₃ = T * t₁ := by dsimp [t₃, T, t₁]; abel_mul
  have hratio : c t₂ t₁ / c t₄ t₃ = c T t₁ / c t₄ T := by
    rw [ht₂, ht₃, div_eq_div_iff_mul_eq_mul, mul_comm _ (c t₄ T)]
    simpa only [mul_comm (c t₄ (T * t₁)) (c T t₁)] using c.cocycle t₄ T t₁
  have hsquare : c T t₁ / c t₄ T =
      c R t₁ / c R t₄ * c.squareSymbol R t₄ * c.squareSymbol u t₁ *
        c.squareSymbol u t₄ := by
    calc
      _ = c R t₁ / c R t₄ * (c R t₄ / c t₄ R) * c.squareSymbol u t₁ *
          c.squareSymbol u t₄ := by
        rw [hT, c.square_shift_left, c.square_shift_right, c.squareSymbol_swap t₄ u]
        abel_mul
      _ = _ := by rw [← c.square_right_eq_div, ← c.squareSymbol_apply]
  change _ = c S (R * t₄) / c S t₄
  simp only [factorOnUnits_eq]
  calc
    _ = (c.quotientFactor a b p * c.quotientFactor p d r /
          (c.quotientFactor a q r * c.quotientFactor b d q)) *
        (c.squareSymbol q b * c.squareSymbol r a /
          (c.squareSymbol p a * c.squareSymbol r p)) := by abel_mul
    _ = (c t₂ t₁ / c t₄ t₃) * c.squareSymbol t₁ d *
        (c.squareSymbol q b * c.squareSymbol r a /
          (c.squareSymbol p a * c.squareSymbol r p)) := by
      rw [c.quotientFactor_defect]
    _ = c R t₁ / c R t₄ *
        (c.squareSymbol R t₄ * c.squareSymbol u t₁ * c.squareSymbol u t₄ *
          c.squareSymbol t₁ d * (c.squareSymbol q b * c.squareSymbol r a /
            (c.squareSymbol p a * c.squareSymbol r p))) := by
      rw [hratio, hsquare]
      ac_rfl
    _ = c R (S * t₄) / c R t₄ * (c.squareSymbol R S)⁻¹ := by
      rw [c.defect_square_terms, ht₁]
    _ = _ := c.cocycle_ratio R S t₄

private theorem sl2_mul_entry (g h : SL(2, F)) (i j : Fin 2) :
    (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := by
  change ((g : Matrix (Fin 2) (Fin 2) F) * (h : Matrix (Fin 2) (Fin 2) F)) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

local notation "χ" => sl2BruhatUnit

private theorem bruhatUnit_mul_of_left_triangular (g h : SL(2, F)) (hg : g 1 0 = 0) :
    χ (g * h) = χ g * χ h := by
  have hentry (j : Fin 2) : (g * h) 1 j = g 1 1 * h 1 j := by
    rw [sl2_mul_entry, hg, zero_mul, zero_add]
  apply Units.ext
  rw [Units.val_mul, coe_sl2BruhatUnit_of_eq_zero g hg]
  by_cases hh : h 1 0 = 0
  · have hgh : (g * h) 1 0 = 0 := by rw [hentry, hh, mul_zero]
    rw [coe_sl2BruhatUnit_of_eq_zero _ hgh, coe_sl2BruhatUnit_of_eq_zero h hh, hentry]
  · have hgh : (g * h) 1 0 ≠ 0 := by
      rw [hentry]
      exact mul_ne_zero (sl2_lowerRight_ne_zero g hg) hh
    rw [coe_sl2BruhatUnit_of_ne_zero _ hgh, coe_sl2BruhatUnit_of_ne_zero h hh, hentry]

private theorem bruhatUnit_mul_of_right_triangular (g h : SL(2, F))
    (hg : g 1 0 ≠ 0) (hh : h 1 0 = 0) :
    χ (g * h) = χ g / χ h := by
  have hdet := h.det_coe
  rw [Matrix.det_fin_two, hh, mul_zero, sub_zero] at hdet
  have hentry : (g * h) 1 0 = g 1 0 * h 0 0 := by
    rw [sl2_mul_entry, hh, mul_zero, add_zero]
  have hgh : (g * h) 1 0 ≠ 0 := by
    rw [hentry]
    exact mul_ne_zero hg (left_ne_zero_of_mul_eq_one hdet)
  have h00 : h 0 0 = (h 1 1)⁻¹ := eq_inv_of_mul_eq_one_left hdet
  apply Units.ext
  rw [Units.val_div_eq_div_val, coe_sl2BruhatUnit_of_ne_zero _ hgh,
    coe_sl2BruhatUnit_of_ne_zero g hg, coe_sl2BruhatUnit_of_eq_zero h hh,
    hentry, h00, div_eq_mul_inv]

private theorem sl2_inv_lowerLeft (g : SL(2, F)) : g⁻¹ 1 0 = -g 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rfl

private theorem bruhatUnit_of_mul_triangular (g h : SL(2, F)) (hg : g 1 0 ≠ 0)
    (hgh : (g * h) 1 0 = 0) :
    χ h = -χ g / χ (g * h) := by
  have hgi : g⁻¹ 1 0 ≠ 0 := by
    rw [sl2_inv_lowerLeft]
    exact neg_ne_zero.mpr hg
  have hχ : χ g⁻¹ = -χ g := by
    apply Units.ext
    rw [Units.val_neg, coe_sl2BruhatUnit_of_ne_zero _ hgi,
      coe_sl2BruhatUnit_of_ne_zero g hg, sl2_inv_lowerLeft]
  have he := bruhatUnit_mul_of_right_triangular g⁻¹ (g * h) hgi hgh
  simpa only [inv_mul_cancel_left, hχ] using he

private theorem bruhatRatios (g h k : SL(2, F)) :
    let a := χ g
    let b := χ h
    let d := χ k
    let p := χ (g * h)
    let q := χ (h * k)
    let r := χ (g * h * k)
    let R := a * d / (p * q)
    let S := b * r / (p * q)
    R = 1 ∨ S = 1 ∨ R = -S ∨ (R : F) + (S : F) = 1 := by
  intro a b d p q r R S
  by_cases hg : g 1 0 = 0
  · have hp : p = a * b := bruhatUnit_mul_of_left_triangular g h hg
    have hr : r = a * q := by
      simpa only [r, ← mul_assoc] using bruhatUnit_mul_of_left_triangular g (h * k) hg
    refine Or.inr (Or.inl ?_)
    simp only [S, hp, hr]
    abel_mul
  by_cases hh : h 1 0 = 0
  · have hp : p = a / b := bruhatUnit_mul_of_right_triangular g h hg hh
    have hq : q = b * d := bruhatUnit_mul_of_left_triangular h k hh
    refine Or.inl ?_
    simp only [R, hp, hq]
    abel_mul
  by_cases hgh : (g * h) 1 0 = 0
  · have hb : b = -a / p := bruhatUnit_of_mul_triangular g h hg hgh
    have hr : r = p * d := bruhatUnit_mul_of_left_triangular (g * h) k hgh
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [R, S, hb, hr, neg_div, neg_mul, neg_neg]
    abel_mul
  by_cases hk : k 1 0 = 0
  · have hq : q = b / d := bruhatUnit_mul_of_right_triangular h k hh hk
    have hr : r = p / d := bruhatUnit_mul_of_right_triangular (g * h) k hgh hk
    refine Or.inr (Or.inl ?_)
    simp only [S, hq, hr]
    abel_mul
  by_cases hhk : (h * k) 1 0 = 0
  · have hd : d = -b / q := bruhatUnit_of_mul_triangular h k hh hhk
    have hr : r = a / q := by
      simpa only [r, ← mul_assoc] using bruhatUnit_mul_of_right_triangular g (h * k) hg hhk
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [R, S, hd, hr, neg_div, mul_neg]
    congr 1
    abel_mul
  by_cases hghk : (g * h * k) 1 0 = 0
  · have hq : q = -a / r := by
      have hzero : (g * (h * k)) 1 0 = 0 := by simpa only [← mul_assoc] using hghk
      simpa only [r, ← mul_assoc] using bruhatUnit_of_mul_triangular g (h * k) hg hzero
    have hd : d = -p / r := bruhatUnit_of_mul_triangular (g * h) k hgh hghk
    refine Or.inl ?_
    simp only [R, hq, hd, mul_neg, neg_div r a, neg_div r p, neg_div_neg_eq]
    abel_mul
  refine Or.inr (Or.inr (Or.inr ?_))
  have hsum : (a : F) * (d : F) + (b : F) * (r : F) = (p : F) * (q : F) := by
    dsimp only [a, b, d, p, q, r]
    rw [coe_sl2BruhatUnit_of_ne_zero g hg, coe_sl2BruhatUnit_of_ne_zero h hh,
      coe_sl2BruhatUnit_of_ne_zero k hk, coe_sl2BruhatUnit_of_ne_zero _ hgh,
      coe_sl2BruhatUnit_of_ne_zero _ hhk, coe_sl2BruhatUnit_of_ne_zero _ hghk]
    have hdet := h.det_coe
    rw [Matrix.det_fin_two] at hdet
    simp only [sl2_mul_entry]
    linear_combination -(g 1 0 * k 1 0) * hdet
  simp only [R, S, Units.val_div_eq_div_val, Units.val_mul, ← add_div, hsum,
    div_self (mul_ne_zero p.ne_zero q.ne_zero)]

/-- Matsumoto's factor satisfies the two-cocycle identity over any field. -/
theorem sl2Factor_cocycle (g h k : SL(2, F)) :
    c.sl2Factor g h * c.sl2Factor (g * h) k =
      c.sl2Factor g (h * k) * c.sl2Factor h k := by
  let a := χ g
  let b := χ h
  let d := χ k
  let p := χ (g * h)
  let q := χ (h * k)
  let r := χ (g * h * k)
  let R := a * d / (p * q)
  let S := b * r / (p * q)
  let t := a * q / r
  have hcases : R = 1 ∨ S = 1 ∨ R = -S ∨ (R : F) + (S : F) = 1 :=
    bruhatRatios g h k
  have hc : c S (R * t) = c S t := by
    rcases hcases with hR | hS | hneg | hsum
    · rw [hR, one_mul]
    · simp only [hS, c.one_left]
    · rw [hneg, neg_mul, ← c.neg_mul_right]
    · have hS : S ≠ 1 := by
        intro h
        exact R.ne_zero (by simpa only [h, Units.val_one, add_eq_right] using hsum)
      have hR : R = oneSubUnit S hS := Units.ext (eq_sub_of_add_eq hsum)
      rw [hR, ← c.one_sub_mul S t hS]
  simp only [sl2Factor_apply, ← mul_assoc g h k]
  apply div_eq_one.mp
  calc
    c.factorOnUnits a b p * c.factorOnUnits p d r /
        (c.factorOnUnits a q r * c.factorOnUnits b d q) =
        c S (R * t) / c S t := c.factorOnUnits_defect a b d p q r
    _ = 1 := by rw [hc, div_self']

attribute [local instance] Langlands.trivialCoefficientAction in
/-- The normalized central two-cocycle on `SL₂(F)` defined by Matsumoto's factor. -/
noncomputable def sl2CentralTwoCocycle : Langlands.CentralTwoCocycle (SL(2, F)) A where
  toFun p := c.sl2Factor p.1 p.2
  cocycle g h k := by
    change c.sl2Factor (g * h) k * c.sl2Factor g h =
      c.sl2Factor h k * c.sl2Factor g (h * k)
    rw [mul_comm (c.sl2Factor (g * h) k), mul_comm (c.sl2Factor h k)]
    exact c.sl2Factor_cocycle g h k
  normalized := c.sl2Factor_one_one

@[simp] theorem sl2CentralTwoCocycle_apply (g h : SL(2, F)) :
    c.sl2CentralTwoCocycle (g, h) = c.sl2Factor g h := rfl

end SteinbergCocycle

/-- Corollary 5.12(a) of Matsumoto's theorem, by a direct calculation in `SL₂`. -/
theorem sl2SteinbergCocycle : SL2SteinbergCocycleStatement.{u, v} := by
  intro F _ A _ c g h k
  exact c.sl2Factor_cocycle g h k

end Langlands.Covering.BrylinskiDeligne
