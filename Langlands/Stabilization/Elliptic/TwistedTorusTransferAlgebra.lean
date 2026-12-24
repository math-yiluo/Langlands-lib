import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Conj

/-! # The group-theoretic core of the twisted torus transfer -/

set_option autoImplicit false

namespace Langlands.Stabilization.Elliptic.TwistedTorusAlgebra

variable {Γ PG PZ PD : Type*} [Group PG] [Group PZ] [Group PD]
variable (act : Γ → PG →* PG) (actZ : Γ → PZ →* PZ) (actD : Γ → PD →* PD)
variable (i : PZ →* PG) (d : PD →* PG)

/-- A central element times an element commutes past powers. -/
theorem mul_pow_of_central (hcent : ∀ z g, i z * g = g * i z) (z : PZ) (e : PD) (m : ℕ) :
    (i z * d e) ^ m = i (z ^ m) * d (e ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ, pow_succ, map_mul, map_mul]
    have h1 : d (e ^ n) * (i z * d e) = i z * (d (e ^ n) * d e) := by
      rw [← mul_assoc, ← hcent z (d (e ^ n)), mul_assoc]
    calc i (z ^ n) * d (e ^ n) * (i z * d e) = i (z ^ n) * (d (e ^ n) * (i z * d e)) := by
          rw [mul_assoc]
      _ = i (z ^ n) * (i z * (d (e ^ n) * d e)) := by rw [h1]
      _ = i (z ^ n) * i z * (d (e ^ n) * d e) := by rw [mul_assoc]

/-- Write a twisted-conjugate of `y = i z * d e` through the decomposition: the central
discrepancy `z⁻¹ σ(z)` has order dividing `m`, and `σ(e ^ m)` is conjugate to `e ^ m` in
the second group. -/
theorem stable_pow
    (hi : ∀ σ z, act σ (i z) = i (actZ σ z)) (hd : ∀ σ e, act σ (d e) = d (actD σ e))
    (hcent : ∀ z g, i z * g = g * i z) (hcomm : ∀ z z' : PZ, z * z' = z' * z)
    (hsurj : ∀ g, ∃ z e, g = i z * d e)
    (hdinj : Function.Injective d)
    (m : ℕ) (hm : ∀ z e, i z = d e → z ^ m = 1)
    (z : PZ) (e : PD) (σ : Γ) (g : PG)
    (hg : act σ (i z * d e) = g * (i z * d e) * g⁻¹) :
    actZ σ z ^ m = z ^ m ∧ ∃ e' : PD, actD σ (e ^ m) = e' * e ^ m * e'⁻¹ := by
  obtain ⟨z', e', rfl⟩ := hsurj g
  rw [map_mul, hi, hd] at hg
  -- the conjugate `g y g⁻¹` is `i z * d (e' e e'⁻¹)`
  have hconj : i z' * d e' * (i z * d e) * (i z' * d e')⁻¹ = i z * d (e' * e * e'⁻¹) := by
    calc i z' * d e' * (i z * d e) * (i z' * d e')⁻¹
        = i z' * (d e' * (i z * d e) * (d e')⁻¹) * (i z')⁻¹ := by group
      _ = d e' * (i z * d e) * (d e')⁻¹ := by
          rw [hcent z' (d e' * (i z * d e) * (d e')⁻¹), mul_inv_cancel_right]
      _ = (d e' * i z) * d e * (d e')⁻¹ := by group
      _ = i z * (d e' * d e * (d e')⁻¹) := by rw [← hcent z (d e')]; group
      _ = i z * d (e' * e * e'⁻¹) := by rw [map_mul d, map_mul d, map_inv d]
  rw [hconj] at hg
  -- the central discrepancy lies in the image of `d`
  have h3 : i (actZ σ z) = i z * (d (e' * e * e'⁻¹) * (d (actD σ e))⁻¹) := by
    rw [eq_mul_inv_of_mul_eq hg, mul_assoc]
  have hdisc : i ((actZ σ z) * z⁻¹) = d (e' * e * e'⁻¹ * (actD σ e)⁻¹) := by
    calc i ((actZ σ z) * z⁻¹)
        = i z * (d (e' * e * e'⁻¹) * (d (actD σ e))⁻¹) * (i z)⁻¹ := by
          rw [map_mul i, map_inv i, h3]
      _ = d (e' * e * e'⁻¹) * (d (actD σ e))⁻¹ := by
          rw [hcent z (d (e' * e * e'⁻¹) * (d (actD σ e))⁻¹), mul_inv_cancel_right]
      _ = d (e' * e * e'⁻¹ * (actD σ e)⁻¹) := by
          rw [map_mul d (e' * e * e'⁻¹), map_inv d (actD σ e)]
  have hz : ((actZ σ z) * z⁻¹) ^ m = 1 := hm _ _ hdisc
  have hzm : actZ σ z ^ m = z ^ m := by
    rw [(show Commute (actZ σ z) z⁻¹ from hcomm _ _).mul_pow, inv_pow, mul_inv_eq_one] at hz
    exact hz
  refine ⟨hzm, e', hdinj ?_⟩
  have hpow : (i (actZ σ z) * d (actD σ e)) ^ m = (i z * d (e' * e * e'⁻¹)) ^ m := by rw [hg]
  rw [mul_pow_of_central i d hcent, mul_pow_of_central i d hcent, hzm] at hpow
  have hpow' := mul_left_cancel hpow
  rw [map_pow (actD σ) e m, hpow', conj_pow]

/-- The assembly step of Kottwitz (1982), Lemma 2.1: if `σ` acts on `w` and on `k` by
conjugation by the same `g`, the centralizer of `w` lies in a commutative subgroup `A`
containing `k`, and `h w h⁻¹` is `σ`-fixed, then `h k h⁻¹` is `σ`-fixed. -/
theorem fixed_of_regular (A : Subgroup PG) (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (w : PG) (hw : ∀ x, x * w = w * x → x ∈ A) (σ : Γ) (g h : PG)
    (hgw : act σ w = g * w * g⁻¹) (hfix : act σ (h * w * h⁻¹) = h * w * h⁻¹)
    (k : PG) (hk : k ∈ A) (hgk : act σ k = g * k * g⁻¹) :
    act σ (h * k * h⁻¹) = h * k * h⁻¹ := by
  set u := h⁻¹ * act σ h * g with hu_def
  have key : ∀ x, act σ x = g * x * g⁻¹ → act σ (h * x * h⁻¹) = h * (u * x * u⁻¹) * h⁻¹ := by
    intro x hx
    rw [map_mul, map_mul, map_inv, hx, hu_def]
    group
  have h1 := key w hgw
  rw [hfix] at h1
  have h2 : w = u * w * u⁻¹ := mul_left_cancel (mul_right_cancel h1)
  have hcw : u * w = w * u := (eq_mul_inv_iff_mul_eq.mp h2).symm
  have huA : u ∈ A := hw u hcw
  rw [key k hgk, hA u huA k hk, mul_inv_cancel_right]

end Langlands.Stabilization.Elliptic.TwistedTorusAlgebra
