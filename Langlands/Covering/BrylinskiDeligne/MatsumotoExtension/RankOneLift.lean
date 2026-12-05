import Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsProof

/-!
# Lifts of a rank-one torus along a Steinberg cocycle

Let `c` be a Steinberg cocycle on `Kˣ` with values in a commutative group `A`, let `A` sit
centrally in a group `H`, and let `L : Kˣ → H` satisfy `L u * L v = c(u, v) L(uv)`. This file
proves the identities among products of such lifts that the commutation of the left and right
Weyl operators needs in the case `σβ = -α` (the analogue of Matsumoto's calculation in §7,
printed p. 46). Each identity is reduced to an identity among values of `c`, which follows
from the cocycle law, from the laws `c(a, b) = c(a, -ab)` and `c(a, b) = c(b⁻¹, a)` of
Matsumoto's Proposition 5.7, and, for `cocycle_identity_d`, from the Steinberg relation
`c(a, b) = c(a, (1 - a) b)` for `a ≠ 1`. For `m = 1`, `cocycle_identity_d` is Matsumoto's
Lemma 7.2(d) (printed p. 45) with `u = -a` and `v = -b`.
-/

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.Covering.BrylinskiDeligne

universe u v w

/-- Prove an equality of units of a field by clearing denominators. -/
macro "unit_eq" : tactic =>
  `(tactic| (apply Units.ext; simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, Units.val_one, Units.val_div_eq_div_val,
    Units.val_mk0]; field_simp; try ring))

section CocycleIdentities

variable {K : Type u} [Field K] {A : Type v} [CommGroup A] (c : SteinbergCocycle K A)

theorem cocycle_inv_sq_self (u : Kˣ) : c (u ^ 2)⁻¹ u = 1 := by
  rw [c.inv_swap, c.inv_inv u⁻¹ (u ^ 2)⁻¹, inv_inv, inv_inv, c.square_right_eq_div, div_self']

theorem cocycle_inv_neg_one (m : Kˣ) : c m⁻¹ (-1) = c m m⁻¹ := by
  rw [c.inv_inv m⁻¹ (-1), inv_inv, c.neg_mul_right m m⁻¹,
    show -(m * m⁻¹) = (-1 : Kˣ)⁻¹ by unit_eq]

/-- A cocycle identity behind `lift_identity_c`. -/
theorem cocycle_identity_c (a m : Kˣ) :
    c m (a * (m ^ 2)⁻¹) * c (-a⁻¹) (a * m⁻¹) = c m⁻¹ m := by
  have h1 := c.cocycle m⁻¹ m (a * (m ^ 2)⁻¹)
  rw [show m⁻¹ * m = 1 by group, show m * (a * (m ^ 2)⁻¹) = a * m⁻¹ by unit_eq, c.one_left,
    mul_one] at h1
  have h2 : c (-a⁻¹) (a * m⁻¹) = c m⁻¹ (a * m⁻¹) := by
    rw [c.inv_swap (-a⁻¹), c.inv_swap m⁻¹, c.neg_mul_right (a * m⁻¹)⁻¹ m⁻¹,
      show -((a * m⁻¹)⁻¹ * m⁻¹) = -a⁻¹ by unit_eq]
  rw [h2, h1, mul_comm]

/-- A cocycle identity with a parameter `m`; for `m = 1` it is Matsumoto's Lemma 7.2(d)
(printed p. 45) with `u = -a` and `v = -b`. It uses the Steinberg relation at the unit
`-m r⁻¹`, whose complementary factor `1 + m r⁻¹` is `ab r⁻¹`. -/
theorem cocycle_identity_d (a b m r : Kˣ) (hr : (r : K) = a * b - m) :
    c (-a⁻¹) m * c (-a⁻¹ * m) (-a * m⁻¹ * r⁻¹) =
      c (-b * r⁻¹) m * c (-b * r⁻¹ * m) (-(b * m)⁻¹) := by
  -- move `m` into the second argument
  have hx := c.cocycle (-a⁻¹) m (-a * m⁻¹ * r⁻¹)
  have hy := c.cocycle (-b * r⁻¹) m (-(b * m)⁻¹)
  rw [hx, hy]
  -- normalize the arguments with `c(p, q) = c(p, -pq)`
  rw [c.neg_mul_right (-a⁻¹), c.neg_mul_right (-b * r⁻¹), c.neg_mul_right m (-a * m⁻¹ * r⁻¹),
    c.neg_mul_right m (-(b * m)⁻¹)]
  rw [show -(-a⁻¹ * (m * (-a * m⁻¹ * r⁻¹))) = -r⁻¹ by unit_eq,
    show -(-b * r⁻¹ * (m * -(b * m)⁻¹)) = -r⁻¹ by unit_eq,
    show -(m * (-a * m⁻¹ * r⁻¹)) = -r⁻¹ * (-a⁻¹)⁻¹ by unit_eq,
    show -(m * -(b * m)⁻¹) = -r⁻¹ * (-b * r⁻¹)⁻¹ by unit_eq]
  -- split `c(m, e x⁻¹)` with the cocycle law and cancel `c(x, e) = c(e, x⁻¹)`
  have hsplit : ∀ x : Kˣ, c x (-r⁻¹) * c m (-r⁻¹ * x⁻¹) = c m (-r⁻¹) * c (m * -r⁻¹) x⁻¹ := by
    intro x
    have h := c.cocycle m (-r⁻¹) x⁻¹
    have hs : c (-r⁻¹) x⁻¹ = c x (-r⁻¹) := by rw [c.inv_swap, inv_inv]
    rw [hs] at h
    calc c x (-r⁻¹) * c m (-r⁻¹ * x⁻¹) = c m (-r⁻¹ * x⁻¹) * c x (-r⁻¹) := mul_comm _ _
      _ = _ := h.symm
  rw [hsplit, hsplit]
  congr 1
  -- the Steinberg relation
  have hz : m * -r⁻¹ ≠ 1 := by
    intro h
    have h' := congrArg (fun u : Kˣ => (u : K)) h
    simp only [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, Units.val_one] at h'
    have hr0 : (r : K) ≠ 0 := r.ne_zero
    field_simp at h'
    rw [hr] at h'
    have : (a : K) * b = 0 := by linear_combination -h'
    exact mul_ne_zero a.ne_zero b.ne_zero this
  rw [c.one_sub_mul (m * -r⁻¹) (-b * r⁻¹)⁻¹ hz]
  congr 1
  apply Units.ext
  simp only [coe_oneSubUnit, Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val]
  have hr0 : (r : K) ≠ 0 := r.ne_zero
  field_simp
  rw [hr]
  ring

theorem cocycle_mul_sq_left (a b : Kˣ) : c (a * b ^ 2) b = c a b := by
  have h1 := c.cocycle a (b ^ 2) b
  have h2 := c.cocycle a b (b ^ 2)
  rw [show b ^ 2 * b = b * b ^ 2 by group, c.square_left_eq_square_right b b] at h1
  replace h1 := h1.trans h2.symm
  -- `c a (b²) c(ab², b) = c a b c(ab, b²)` and `c(x, b²)` is bimultiplicative in `x`
  have hs : c (a * b) (b ^ 2) = c a (b ^ 2) * c b (b ^ 2) := by
    rw [← c.squareSymbol_apply, ← c.squareSymbol_apply, ← c.squareSymbol_apply,
      c.squareSymbol.map_mul_left]
  have hbb : c b (b ^ 2) = 1 := by rw [c.square_right_eq_div, div_self']
  rw [hs, hbb, mul_one] at h1
  calc c (a * b ^ 2) b = (c a (b ^ 2))⁻¹ * (c a (b ^ 2) * c (a * b ^ 2) b) := by group
    _ = (c a (b ^ 2))⁻¹ * (c a b * c a (b ^ 2)) := by rw [h1]
    _ = c a b := by rw [mul_comm (c a b), ← mul_assoc, inv_mul_cancel, one_mul]

theorem cocycle_mul_neg_inv (x b : Kˣ) : c x b * c x (-b⁻¹) = c x (-1) := by
  have h1 := c.cocycle x b (-b⁻¹)
  have hb : c b (-b⁻¹) = 1 := by
    rw [c.neg_mul_right b (-b⁻¹), show -(b * -b⁻¹) = 1 by unit_eq, c.one_right]
  rw [hb, mul_one, show b * -b⁻¹ = -1 by unit_eq] at h1
  have h2 := c.cocycle b x (-b⁻¹)
  have h3 : c b (x * -b⁻¹) = c b x := by
    rw [c.inv_swap b x, c.inv_swap b (x * -b⁻¹), c.neg_mul_left,
      show -((x * -b⁻¹)⁻¹ * b) = x⁻¹ * b ^ 2 by unit_eq, cocycle_mul_sq_left]
  rw [h3, mul_comm b x] at h2
  have h4 : c (x * b) (-b⁻¹) = c x (-b⁻¹) := mul_left_cancel h2
  rw [h4] at h1
  exact h1

/-- The identity computing the torus defect of the Weyl words. -/
theorem cocycle_defect_identity (a b : Kˣ) :
    c a b * c (a * b) (-1) * c b a = c a (-1) * c b (-1) := by
  rw [c.cocycle a b (-1), show b * -1 = -b by unit_eq]
  have h := cocycle_mul_neg_inv c a⁻¹ b
  rw [← c.inv_swap b a] at h
  rw [c.inv_inv a (-b), c.inv_inv a (-1), show (-b)⁻¹ = -b⁻¹ by unit_eq,
    show (-1 : Kˣ)⁻¹ = -1 by unit_eq, ← h]
  ac_rfl

end CocycleIdentities

section Lifts

variable {K : Type u} [Field K] {A : Type v} [CommGroup A] (c : SteinbergCocycle K A)
  {H : Type w} [Group H] (incl : A →* H) (hcomm : ∀ a z, incl a * z = z * incl a)
  (L : Kˣ → H) (hL : ∀ u v, L u * L v = incl (c u v) * L (u * v))

include hL in
theorem lift_one : L 1 = 1 := by
  have h := hL 1 1
  rw [mul_one, c.one_one, map_one, one_mul] at h
  exact mul_eq_left.mp h

/-- The product `incl x * L u` of a central coefficient and a lift. -/
def liftCoord (x : A) (u : Kˣ) : H := incl x * L u

include hcomm hL in
theorem liftCoord_mul (x y : A) (u v : Kˣ) :
    liftCoord incl L x u * liftCoord incl L y v = liftCoord incl L (x * y * c u v) (u * v) := by
  simp only [liftCoord]
  rw [mul_assoc, ← mul_assoc (L u), ← hcomm, mul_assoc (incl y), hL, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul]

include hcomm hL in
theorem liftCoord_inv (x : A) (u : Kˣ) :
    (liftCoord incl L x u)⁻¹ = liftCoord incl L (x⁻¹ * (c u u⁻¹)⁻¹) u⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, liftCoord_mul c incl hcomm L hL, mul_inv_cancel,
    show x * (x⁻¹ * (c u u⁻¹)⁻¹) * c u u⁻¹ = 1 by group, liftCoord, map_one, one_mul,
    lift_one c incl L hL]

theorem lift_eq_liftCoord (u : Kˣ) : L u = liftCoord incl L 1 u := by
  rw [liftCoord, map_one, one_mul]

theorem incl_mul_liftCoord (x y : A) (u : Kˣ) :
    incl y * liftCoord incl L x u = liftCoord incl L (y * x) u := by
  rw [liftCoord, liftCoord, ← mul_assoc, ← map_mul]

include hcomm hL in
/-- An identity of lifts, used in the zero-parameter branches of the case `σβ = -α` of the
commutation of the left and right Weyl operators. -/
theorem lift_identity_c (a m : Kˣ) :
    L (-m⁻¹) = L (-a⁻¹) * (L m⁻¹)⁻¹ * L (a * (m ^ 2)⁻¹) := by
  simp only [lift_eq_liftCoord incl L, liftCoord_inv c incl hcomm L hL,
    liftCoord_mul c incl hcomm L hL]
  congr 1
  · simp only [inv_inv, one_mul, inv_one, mul_one]
    rw [mul_assoc, c.cocycle, show m * (a * (m ^ 2)⁻¹) = a * m⁻¹ by unit_eq,
      mul_comm (c (-a⁻¹) (a * m⁻¹)), cocycle_identity_c, inv_mul_cancel]
  · unit_eq

include hcomm hL in
/-- The identity of lifts deduced from `cocycle_identity_d`, used where both parameters are
units in the case `σβ = -α` of the commutation of the left and right Weyl operators. -/
theorem lift_identity_d (a b m r : Kˣ) (hr : (r : K) = a * b - m) :
    L (-a⁻¹) * (L m⁻¹)⁻¹ * L (-a * m⁻¹ * r⁻¹) =
      L (-b * r⁻¹) * (L m⁻¹)⁻¹ * L (-(b * m)⁻¹) := by
  simp only [lift_eq_liftCoord incl L, liftCoord_inv c incl hcomm L hL,
    liftCoord_mul c incl hcomm L hL]
  congr 1
  · simp only [inv_inv, one_mul, inv_one, mul_one]
    rw [mul_assoc (c m⁻¹ m)⁻¹ (c (-a⁻¹) m), mul_assoc (c m⁻¹ m)⁻¹ (c (-b * r⁻¹) m),
      cocycle_identity_d c a b m r hr]
  · unit_eq

end Lifts

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
