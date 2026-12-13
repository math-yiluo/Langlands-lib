import Langlands.Shimura.Unitary.Involution
import Mathlib.Algebra.Algebra.Basic

/-! # Coordinates on the fibers of a Hermitian form with a hyperbolic plane -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {K B E : Type*} [Field K] [CharZero K] [Ring B] [Algebra K B]
  (σ : AlgebraInvolution K B) (q : E → B)

/-- Adjoin a hyperbolic plane to the diagonal value function `q`. -/
def hyperbolicValue (x : E) (y z : B) : B := q x + (σ y * z + σ z * y)

/-- The free skew coordinate on the chart where `y` is a unit. -/
def hyperbolicSkew (y z : B) : B := (2 : K)⁻¹ • (σ y * z - σ z * y)

/-- Solve for the last coordinate from the level `i` and skew parameter `w`. -/
def hyperbolicLast (i : B) (x : E) (y : Bˣ) (w : B) : B :=
  (↑(σ.units y)⁻¹ : B) * ((2 : K)⁻¹ • (i - q x) + w)

private theorem twice_half (a : B) : (2 : K)⁻¹ • (a + a) = a := by
  rw [← two_smul K a, inv_smul_smul₀ two_ne_zero]

omit [CharZero K] in
private theorem hyperbolicLast_pair (i : B) (hi : σ i = i) (x : E) (hx : σ (q x) = q x)
    (y : Bˣ) (w : B) (hw : σ w = -w) :
    σ y * σ.hyperbolicLast q i x y w = (2 : K)⁻¹ • (i - q x) + w ∧
    σ (σ.hyperbolicLast q i x y w) * y = (2 : K)⁻¹ • (i - q x) - w := by
  have h : σ y * σ.hyperbolicLast q i x y w = (2 : K)⁻¹ • (i - q x) + w := by
    rw [hyperbolicLast, ← σ.units_val, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨h, ?_⟩
  simpa only [apply_mul, apply_apply, apply_add, apply_smul, map_sub, hi, hx, hw,
    sub_eq_add_neg, map_neg] using congrArg σ.linear h

/-- Both the equation of the fiber and the chosen skew coordinate hold. -/
theorem hyperbolicValue_skew_last (i : B) (hi : σ i = i) (x : E) (hx : σ (q x) = q x)
    (y : Bˣ) (w : B) (hw : σ w = -w) :
    σ.hyperbolicValue q x y (σ.hyperbolicLast q i x y w) = i ∧
    σ.hyperbolicSkew y (σ.hyperbolicLast q i x y w) = w := by
  obtain ⟨h₁, h₂⟩ := σ.hyperbolicLast_pair q i hi x hx y w hw
  rw [hyperbolicValue, hyperbolicSkew, h₁, h₂]
  constructor
  · rw [add_add_sub_cancel, ← smul_add, twice_half, add_sub_cancel]
  · rw [add_sub_sub_cancel, twice_half]

theorem hyperbolicLast_value_skew (x : E) (y : Bˣ) (z : B) :
    σ.hyperbolicLast q (σ.hyperbolicValue q x y z) x y (σ.hyperbolicSkew y z) = z := by
  rw [hyperbolicLast, hyperbolicValue, hyperbolicSkew, add_sub_cancel_left,
    ← smul_add, add_add_sub_cancel, twice_half, ← σ.units_val, ← mul_assoc, Units.inv_mul, one_mul]

omit [CharZero K] in
theorem apply_hyperbolicSkew (y z : B) :
    σ (σ.hyperbolicSkew y z) = -σ.hyperbolicSkew y z := by
  rw [hyperbolicSkew, apply_smul, map_sub, apply_mul, apply_mul, apply_apply, apply_apply,
    ← smul_neg, neg_sub]

/-- On each line in the last coordinate, the fiber is parametrized by the
negative eigenspace of the involution. -/
def hyperbolicFiberEquiv (i : B) (hi : σ i = i) (x : E) (hx : σ (q x) = q x) (y : Bˣ) :
    LinearMap.ker (σ.linear + LinearMap.id) ≃ {z : B // σ.hyperbolicValue q x y z = i} where
  toFun w := ⟨σ.hyperbolicLast q i x y w,
    (σ.hyperbolicValue_skew_last q i hi x hx y w (eq_neg_of_add_eq_zero_left w.property)).1⟩
  invFun z := ⟨σ.hyperbolicSkew y z,
    show σ (σ.hyperbolicSkew y z) + σ.hyperbolicSkew y z = 0 by
      rw [apply_hyperbolicSkew, neg_add_cancel]⟩
  left_inv w := Subtype.ext
    (σ.hyperbolicValue_skew_last q i hi x hx y w (eq_neg_of_add_eq_zero_left w.property)).2
  right_inv z := Subtype.ext (show σ.hyperbolicLast q i x y (σ.hyperbolicSkew y z) = z by
    simpa only [z.property] using σ.hyperbolicLast_value_skew q x y z)

variable [SMul K E]

/-- The first coordinate dilates with weight one, while the level and the
skew coordinate have weight two. -/
theorem hyperbolicLast_smul (t : Kˣ) (i : B) (x : E) (y : Bˣ) (w : B)
    (hx : q ((t : K) • x) = (t : K) ^ 2 • q x) :
    σ.hyperbolicLast q ((t : K) ^ 2 • i) ((t : K) • x) (t • y) ((t : K) ^ 2 • w) =
      (t : K) • σ.hyperbolicLast q i x y w := by
  have hu : σ.units (t • y) = t • σ.units y := by
    ext
    simp only [units_val, Units.val_smul, Units.smul_def, apply_smul]
  rw [hyperbolicLast, hyperbolicLast, hx, ← smul_sub, smul_comm (2 : K)⁻¹,
    ← smul_add, hu, Units.smul_inv, Units.val_smul, Units.smul_def, Units.val_inv_eq_inv_val,
    smul_mul_assoc, mul_smul_comm, smul_smul, sq, inv_mul_cancel_left₀ (Units.ne_zero t)]

end Langlands.Shimura.AlgebraInvolution
