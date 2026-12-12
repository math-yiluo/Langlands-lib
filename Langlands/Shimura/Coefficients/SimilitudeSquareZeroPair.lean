import Langlands.Shimura.Coefficients.SimilitudeIdempotentTorus
import Langlands.Shimura.Coefficients.SimilitudeUnipotentCurves

/-! # Opposite square-zero directions in similitude groups -/

noncomputable section

namespace Langlands.Shimura.AlgebraInvolution

open AlgebraicCurve
open scoped TensorProduct Polynomial

set_option autoImplicit false

section PolynomialAction

variable {k S A W : Type} [Field k] [Field S] [Algebra k S] [CharZero S]
  [Ring A] [Algebra k A] [AddCommGroup W] [Module k W]
  {σ : AlgebraInvolution k A} (ρ : σ.AlgebraicRepresentation W)

/-- In characteristic zero, a square-zero one-parameter subgroup acts trivially
whenever its point at parameter one does. -/
theorem AlgebraicRepresentation.act_squareZeroPoint_eq_one_of_act_one
    (X : S ⊗[k] A) (hX : σ.baseChange S X = -X) (hXX : X * X = 0)
    (h : ρ.act S (σ.squareZeroPoint X hX hXX 1) = 1) (s : S) :
    ρ.act S (σ.squareZeroPoint X hX hXX s) = 1 := by
  have hnat (n : ℕ) : ρ.act S (σ.squareZeroPoint X hX hXX (n : S)) = 1 := by
    induction n with
    | zero => rw [Nat.cast_zero, σ.squareZeroPoint_zero, _root_.map_one]
    | succ n ih => rw [Nat.cast_succ, σ.squareZeroPoint_add, _root_.map_mul, ih, h, mul_one]
  apply LinearEquiv.ext
  intro v
  change ρ.act S (σ.squareZeroPoint X hX hXX s) v = v
  by_contra hn
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero S (sub_ne_zero.mpr hn)
  let g := σ.squareZeroPolynomialPoint X hX hXX
  let p := coefficient ℓ (ρ.act S[X] g (constantVector v))
  have he (t : S) : p.eval t = ℓ (ρ.act S (σ.squareZeroPoint X hX hXX t) v) := by
    have hc := coefficient_act_map ρ (Polynomial.aeval t) g v ℓ
    dsimp only [g] at hc
    rw [σ.polynomialPoint_squareZero, constantVector_self, coefficient_self] at hc
    simpa only [p, g, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
      using hc.symm
  have hp : p = Polynomial.C (ℓ v) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := S))).mono ?_
    rintro _ ⟨n, rfl⟩
    change p.eval (n : S) = (Polynomial.C (ℓ v)).eval (n : S)
    rw [he, hnat, Polynomial.eval_C]
    rfl
  have hv := congrArg (Polynomial.eval s) hp
  rw [he, Polynomial.eval_C] at hv
  exact hℓ (by rw [map_sub, hv, sub_self])

end PolynomialAction

variable {k S A : Type} [Field k] [Field S] [Algebra k S] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A)

/-- Two anti-invariant square-zero elements that restrict to inverse maps
between their image summands. -/
structure SquareZeroPair where
  upper : S ⊗[k] A
  lower : S ⊗[k] A
  upper_involution : σ.baseChange S upper = -upper
  lower_involution : σ.baseChange S lower = -lower
  upper_square : upper * upper = 0
  lower_square : lower * lower = 0
  upper_lower_upper : (upper * lower) * upper = upper
  lower_upper_lower : (lower * upper) * lower = lower

namespace SquareZeroPair

variable {σ} (b : SquareZeroPair (S := S) σ)

local notation "X" => b.upper
local notation "Y" => b.lower
local notation "P" => b.upper * b.lower
local notation "Q" => b.lower * b.upper
local notation "U" => σ.squareZeroPoint X b.upper_involution b.upper_square
local notation "L" => σ.squareZeroPoint Y b.lower_involution b.lower_square

theorem idempotent : P * P = P := by
  rw [← mul_assoc, b.upper_lower_upper]

theorem involution_idempotent : σ.baseChange S P = Q := by
  rw [(σ.baseChange S).apply_mul, b.upper_involution, b.lower_involution, neg_mul_neg]

private theorem idempotent_mul_opposite : P * Q = 0 := by
  calc
    _ = (X * (Y * Y)) * X := by simp only [mul_assoc]
    _ = 0 := by rw [b.lower_square, mul_zero, zero_mul]

private theorem opposite_mul_idempotent : Q * P = 0 := by
  calc
    _ = (Y * (X * X)) * Y := by simp only [mul_assoc]
    _ = 0 := by rw [b.upper_square, mul_zero, zero_mul]

theorem commute_involution : Commute P (σ.baseChange S P) := by
  rw [b.involution_idempotent]
  exact b.idempotent_mul_opposite.trans b.opposite_mul_idempotent.symm

/-- The multiplier-one torus acting by reciprocal scalars on the paired summands. -/
def idempotentPoint (u : Sˣ) : σ.Points S :=
  σ.pairedIdempotentPoint P b.idempotent b.commute_involution u

private def weylPoint (u : Sˣ) : σ.Points S :=
  U (u : S) * L (-(↑u⁻¹ : S)) * U (u : S)

private theorem weylPoint_val (u : Sˣ) :
    ((b.weylPoint u).val.1 : S ⊗[k] A) =
      1 - P - Q + (u : S) • X - (↑u⁻¹ : S) • Y := by
  change ((1 + (u : S) • X) * (1 + (-(↑u⁻¹ : S)) • Y)) * (1 + (u : S) • X) = _
  have hmul :
      (1 + (u : S) • X) * (1 - (↑u⁻¹ : S) • Y) =
        1 + (u : S) • X - (↑u⁻¹ : S) • Y - P := by
    simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_smul_comm, Units.mul_inv, one_smul]
    rw [sub_add_eq_sub_sub]
  have hright :
      (1 + (u : S) • X - (↑u⁻¹ : S) • Y - P) * ((u : S) • X) =
        (u : S) • X - Q - (u : S) • X := by
    rw [sub_mul, sub_mul, add_mul, one_mul, smul_mul_smul_comm, b.upper_square, smul_zero,
      smul_mul_smul_comm, Units.inv_mul, one_smul, mul_smul_comm, b.upper_lower_upper, add_zero]
  rw [neg_smul, ← sub_eq_add_neg, hmul, mul_add, mul_one, hright]
  abel

private theorem idempotentPoint_mul_weylPoint (u : Sˣ) :
    b.idempotentPoint u * b.weylPoint 1 = b.weylPoint u := by
  let w : S ⊗[k] A := 1 - P - Q + X - Y
  have hw : ((b.weylPoint 1).val.1 : S ⊗[k] A) = w := by
    simpa [w] using b.weylPoint_val 1
  have hPY : P * Y = 0 := by rw [mul_assoc, b.lower_square, mul_zero]
  have hQX : Q * X = 0 := by rw [mul_assoc, b.upper_square, mul_zero]
  have hQQ : Q * Q = Q := by rw [← mul_assoc, b.lower_upper_lower]
  have hPw : P * w = X := by
    simp only [w, mul_sub, mul_add, mul_one, b.idempotent, b.idempotent_mul_opposite,
      b.upper_lower_upper, hPY, sub_self, sub_zero, zero_add]
  have hQw : Q * w = -Y := by
    simp only [w, mul_sub, mul_add, mul_one, b.opposite_mul_idempotent, hQQ,
      b.lower_upper_lower, hQX, sub_zero, sub_self, zero_add, zero_sub]
  have hprod :
      (1 + ((u : S) - 1) • P) * (1 + ((↑u⁻¹ : S) - 1) • Q) =
        1 + ((u : S) - 1) • P + ((↑u⁻¹ : S) - 1) • Q := by
    rw [mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm, b.idempotent_mul_opposite,
      smul_zero, add_zero]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ((b.idempotentPoint u).val.1 : S ⊗[k] A) *
      ((b.weylPoint 1).val.1 : S ⊗[k] A) = ((b.weylPoint u).val.1 : S ⊗[k] A)
    rw [idempotentPoint, σ.pairedIdempotentPoint_val, b.involution_idempotent, hprod, hw,
      b.weylPoint_val, add_mul, add_mul, one_mul, smul_mul_assoc, hPw, smul_mul_assoc, hQw]
    simp only [w, smul_neg, sub_smul, one_smul]
    abel
  · change (1 : Sˣ) * (1 * 1 * 1) = 1 * 1 * 1
    exact one_mul _

private theorem weylPoint_mul_upper (s : S) :
    b.weylPoint 1 * U (-s) = L s * b.weylPoint 1 := by
  let w : S ⊗[k] A := 1 - P - Q + X - Y
  have hw : ((b.weylPoint 1).val.1 : S ⊗[k] A) = w := by
    simpa [w] using b.weylPoint_val 1
  have hQX : Q * X = 0 := by rw [mul_assoc, b.upper_square, mul_zero]
  have hYQ : Y * Q = 0 := by rw [← mul_assoc, b.lower_square, zero_mul]
  have hYP : Y * P = Y := by rw [← mul_assoc, b.lower_upper_lower]
  have hwX : w * X = -Q := by
    simp only [w, sub_mul, add_mul, one_mul, b.upper_lower_upper, hQX,
      b.upper_square, sub_self, add_zero, zero_sub]
  have hYw : Y * w = Q := by
    simp only [w, mul_sub, mul_add, mul_one, hYP, hYQ, b.lower_square,
      sub_self, sub_zero, zero_add]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change ((b.weylPoint 1).val.1 : S ⊗[k] A) * (1 + (-s) • X) =
      (1 + s • Y) * ((b.weylPoint 1).val.1 : S ⊗[k] A)
    rw [hw, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      hwX, hYw, neg_smul, smul_neg, neg_neg]
  · change (1 * 1 * 1 : Sˣ) * 1 = 1 * (1 * 1 * 1)
    simp only [mul_one]

variable {W : Type} [AddCommGroup W] [Module k W]
  (ρ : σ.AlgebraicRepresentation W)

/-- If the upper square-zero curve acts trivially, the paired torus acts trivially. -/
theorem act_idempotentPoint_eq_one (h : ∀ s : S, ρ.act S (U s) = 1) (u : Sˣ) :
    ρ.act S (b.idempotentPoint u) = 1 := by
  have hl (s : S) : ρ.act S (L s) = 1 := by
    have hs := congrArg (ρ.act S) (b.weylPoint_mul_upper s)
    rw [_root_.map_mul, _root_.map_mul, h, mul_one] at hs
    exact (mul_right_cancel (hs.symm.trans (one_mul _).symm))
  have hw (t : Sˣ) : ρ.act S (b.weylPoint t) = 1 := by
    simp only [weylPoint, _root_.map_mul, h, hl, mul_one]
  have ht := congrArg (ρ.act S) (b.idempotentPoint_mul_weylPoint u)
  rwa [_root_.map_mul, hw, hw, mul_one] at ht

/-- In characteristic zero, triviality at the upper point of parameter one
already implies triviality on the paired torus. -/
theorem act_idempotentPoint_eq_one_of_act_upper_one [CharZero S]
    (h : ρ.act S (U 1) = 1) (u : Sˣ) : ρ.act S (b.idempotentPoint u) = 1 :=
  b.act_idempotentPoint_eq_one ρ
    (ρ.act_squareZeroPoint_eq_one_of_act_one X b.upper_involution b.upper_square h) u

end SquareZeroPair

end Langlands.Shimura.AlgebraInvolution
