import Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsStatement
import Langlands.GroupTheory.CocycleExtensionCommutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Ring

/-!
# Proof of Matsumoto's Steinberg cocycle identities

This module proves `SteinbergCocycleLawsStatement`, Matsumoto's Proposition 5.7(a)–(d),
printed pp. 28–29 (PDF pp. 29–30). Source `matsumoto-1969-sous-groupes-arithmetiques`,
SHA-256 `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
-/

open scoped commutatorElement

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.KTheory
open NormalizedTwoCocycle.Extension

universe u v

attribute [local instance] Langlands.trivialCoefficientAction

namespace SteinbergCocycle

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]
variable (c : SteinbergCocycle F A)

/-- Multiplying the second argument by the negative of the first preserves the value. -/
theorem neg_mul_right (a b : Fˣ) : c a b = c a (-(a * b)) := by
  by_cases ha : a = 1
  · simp only [ha, c.one_left]
  have ha' : a⁻¹ ≠ 1 := fun h => ha (inv_eq_one.mp h)
  have hfactor : oneSubUnit a ha * (oneSubUnit a⁻¹ ha')⁻¹ = -a := by
    apply mul_inv_eq_iff_eq_mul.mpr
    apply Units.ext
    change 1 - (a : F) = -(a : F) * (1 - (↑a⁻¹ : F))
    rw [Units.val_inv_eq_inv_val, mul_sub, mul_one, neg_mul, mul_inv_cancel₀ a.ne_zero]
    ring
  calc
    c a b = c a⁻¹ b⁻¹ := c.inv_inv a b
    _ = c a⁻¹ (oneSubUnit a⁻¹ ha' * b⁻¹) := c.one_sub_mul _ _ ha'
    _ = c a ((oneSubUnit a⁻¹ ha')⁻¹ * b) := by
      rw [c.inv_inv a⁻¹ (oneSubUnit a⁻¹ ha' * b⁻¹), _root_.inv_inv, mul_inv_rev,
        _root_.inv_inv, mul_comm b]
    _ = c a (oneSubUnit a ha * ((oneSubUnit a⁻¹ ha')⁻¹ * b)) := c.one_sub_mul _ _ ha
    _ = c a (-(a * b)) := by rw [← mul_assoc, hfactor, _root_.neg_mul]

@[simp] theorem neg_inv_right (a : Fˣ) : c a (-a⁻¹) = 1 := by
  rw [c.neg_mul_right a (-a⁻¹), mul_neg, neg_neg, mul_inv_cancel, c.one_right]

/-- The value with a square in the second argument is the quotient by the swapped value. -/
theorem square_right_eq_div (a b : Fˣ) : c a (b ^ 2) = c a b / c b a := by
  have h : c b a * c (a * b) b = c b b := by
    have hc := c.cocycle b a (-a⁻¹)
    have hleft : -((b * a) * (-a⁻¹)) = b := by
      rw [mul_neg, neg_neg, mul_assoc, mul_inv_cancel, mul_one]
    have hright : a * (-a⁻¹) = (-1 : Fˣ) := by rw [mul_neg, mul_inv_cancel]
    rw [hright, c.neg_inv_right, mul_one, c.neg_mul_right (b * a) (-a⁻¹), hleft,
      mul_comm b a, c.neg_mul_right b (-1), mul_neg, mul_one, neg_neg] at hc
    exact hc
  apply eq_div_iff_mul_eq'.mpr
  apply mul_right_cancel (b := c (a * b) b)
  calc
    c a (b ^ 2) * c b a * c (a * b) b = c a (b ^ 2) * c b b := by rw [mul_assoc, h]
    _ = c a b * c (a * b) b := by simpa only [pow_two] using (c.cocycle a b b).symm

private theorem square_right_inv_swap (a b : Fˣ) : c a (b ^ 2) = (c b (a ^ 2))⁻¹ := by
  rw [c.square_right_eq_div a b, c.square_right_eq_div b a, inv_div]

private theorem commutator_eq_square (x y : c.toCentralTwoCocycle.Extension) :
    ⁅x, y⁆ = inl c.toCentralTwoCocycle (c x.right (y.right ^ 2)) := by
  rw [commutator_eq_inl_div _ (fun _ _ => rfl)]
  change inl c.toCentralTwoCocycle (c x.right y.right / c y.right x.right) = _
  rw [c.square_right_eq_div]

private theorem square_right_mul_left (a b d : Fˣ) :
    c (a * b) (d ^ 2) = c a (d ^ 2) * c b (d ^ 2) := by
  let σ := c.toCentralTwoCocycle
  let x := sectionMap σ a
  let y := sectionMap σ b
  let z := sectionMap σ d
  apply inl_injective σ
  rw [map_mul]
  calc
    _ = ⁅x * y, z⁆ := (c.commutator_eq_square (x * y) z).symm
    _ = ⁅x, z⁆ * ⁅y, z⁆ := by
      have hcenter : ⁅y, z⁆ ∈ Subgroup.center σ.Extension := by
        rw [c.commutator_eq_square]
        exact σ.inl_mem_center _
      have hcomm := Subgroup.mem_center_iff.mp hcenter
      rw [commutatorElement_mul_left_eq_conj_mul, hcomm x, mul_inv_cancel_right]
      exact (hcomm ⁅x, z⁆).symm
    _ = _ := by
      rw [c.commutator_eq_square x z, c.commutator_eq_square y z]
      rfl

/-- Taking the square of the second argument gives a bilinear Steinberg symbol. -/
def squareSymbol : SteinbergSymbol F A where
  toFun a b := c a (b ^ 2)
  map_mul_left' := c.square_right_mul_left
  map_mul_right' a b d := by
    calc
      c a ((b * d) ^ 2) = (c (b * d) (a ^ 2))⁻¹ := c.square_right_inv_swap _ _
      _ = (c b (a ^ 2))⁻¹ * (c d (a ^ 2))⁻¹ := by
        rw [c.square_right_mul_left, mul_inv_rev, mul_comm]
      _ = c a (b ^ 2) * c a (d ^ 2) := by
        rw [← c.square_right_inv_swap a b, ← c.square_right_inv_swap a d]
  steinberg' a b hab := by
    have hb : (b : F) = 1 - (a : F) := eq_sub_of_add_eq ((add_comm _ _).trans hab)
    have ha : a ≠ 1 := by
      intro h
      simp [h] at hb
    have he : oneSubUnit a ha = b := Units.ext hb.symm
    calc
      c a (b ^ 2) = c a b := by
        simpa only [he, pow_two] using (c.one_sub_mul a b ha).symm
      _ = c a 1 := by simpa only [he, mul_one] using (c.one_sub_mul a 1 ha).symm
      _ = 1 := c.one_right a

@[simp] theorem squareSymbol_apply (a b : Fˣ) : c.squareSymbol a b = c a (b ^ 2) := rfl

private theorem inv_swap_eq_div_square (a b : Fˣ) :
    (c b a)⁻¹ = c a (b ^ 2) / c a b := by
  rw [c.square_right_eq_div, div_div_cancel_left]

/-- Transposition followed by inversion gives a Steinberg cocycle. -/
def transposeInv : SteinbergCocycle F A where
  toFun a b := (c b a)⁻¹
  cocycle a b d := by
    simpa only [mul_inv_rev, mul_comm d b, mul_comm b a] using
      congrArg (fun z : A => z⁻¹) (c.cocycle d b a).symm
  one_one := by simp only [c.one_one, inv_one]
  inv_inv a b := congrArg (fun z : A => z⁻¹) (c.inv_inv b a)
  one_sub_mul a b ha := by
    have hste := c.squareSymbol.steinberg a (oneSubUnit a ha) (by
      rw [coe_oneSubUnit, add_comm, sub_add_cancel])
    have hmul := c.squareSymbol.map_mul_right a (oneSubUnit a ha) b
    simp only [squareSymbol_apply] at hste hmul
    rw [c.inv_swap_eq_div_square a b, c.inv_swap_eq_div_square a (oneSubUnit a ha * b),
      hmul, hste, one_mul, ← c.one_sub_mul a b ha]

@[simp] theorem transposeInv_apply (a b : Fˣ) : c.transposeInv a b = (c b a)⁻¹ := rfl

/-- Multiplying the first argument by the negative of the second preserves the value. -/
theorem neg_mul_left (a b : Fˣ) : c a b = c (-(a * b)) b := by
  apply inv_injective
  simpa only [transposeInv_apply, mul_comm b a] using c.transposeInv.neg_mul_right b a

theorem inv_swap (a b : Fˣ) : c a b = c b⁻¹ a := by
  let t := -(a * b⁻¹)
  have ht : -(t * b) = a := by
    dsimp [t]
    rw [_root_.neg_mul, neg_neg, mul_assoc, inv_mul_cancel, mul_one]
  calc
    c a b = c t b := by simpa only [ht] using (c.neg_mul_left t b).symm
    _ = c t a := by simpa only [ht] using c.neg_mul_right t b
    _ = c b⁻¹ a := by simpa only [t, mul_comm b⁻¹ a] using (c.neg_mul_left b⁻¹ a).symm

theorem square_left_eq_square_right (a b : Fˣ) : c (a ^ 2) b = c a (b ^ 2) := by
  calc
    c (a ^ 2) b = c b⁻¹ (a ^ 2) := c.inv_swap _ _
    _ = (c a ((b⁻¹) ^ 2))⁻¹ := c.square_right_inv_swap _ _
    _ = c a (b ^ 2) := by
      let f : Fˣ →* A := MonoidHom.mk' (fun x => c a (x ^ 2)) (c.squareSymbol.map_mul_right a)
      change (f b⁻¹)⁻¹ = f b
      rw [map_inv, _root_.inv_inv]

private theorem extension_commutative_iff :
    (∀ x y : c.toCentralTwoCocycle.Extension, x * y = y * x) ↔
      ∀ a b : Fˣ, c a (b ^ 2) = 1 := by
  constructor
  · intro h a b
    let x := sectionMap c.toCentralTwoCocycle a
    let y := sectionMap c.toCentralTwoCocycle b
    apply inl_injective c.toCentralTwoCocycle
    rw [map_one]
    exact (c.commutator_eq_square x y).symm.trans
      (commutatorElement_eq_one_iff_mul_comm.mpr (h x y))
  · intro h x y
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [c.commutator_eq_square, h, map_one]

end SteinbergCocycle

/-- Matsumoto's Proposition 5.7 for arbitrary fields and commutative coefficients. -/
theorem steinbergCocycleLaws : SteinbergCocycleLawsStatement.{u, v} := by
  intro F _ A _ c
  refine ⟨fun a b => ⟨c.neg_mul_right a b, c.neg_mul_left a b, c.inv_swap a b,
    c.square_left_eq_square_right a b⟩, c.squareSymbol, c.transposeInv,
    c.squareSymbol_apply, ?_, ?_, ?_, c.extension_commutative_iff⟩
  · intro a
    simp only [c.squareSymbol_apply, pow_two, neg_mul_neg, mul_one, c.one_right]
  · intro a b
    refine ⟨rfl, ?_, ?_⟩
    · rw [c.squareSymbol_apply, c.transposeInv_apply, c.square_left_eq_square_right b a,
        ← c.square_right_inv_swap a b]
    · rw [c.squareSymbol_apply, c.transposeInv_apply, c.square_right_eq_div, div_eq_mul_inv]
  · intro s hs a b
    have hsq : c a (b ^ 2) = (c a b) ^ 2 := by simp only [hs, pow_two, s.map_mul_right]
    refine ⟨?_, (c.squareSymbol_apply a b).trans hsq⟩
    rw [c.transposeInv_apply, c.inv_swap_eq_div_square, hsq, pow_two, mul_div_cancel_right]

end Langlands.Covering.BrylinskiDeligne
