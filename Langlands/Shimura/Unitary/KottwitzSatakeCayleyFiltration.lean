import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentCayley

/-! # Filtration congruences in the upper unipotent Cayley chart -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "U" => upperUnipotentGroup C e
local notation "V" => upperSkewTensor C e
local notation "F" => upperTensorFiltration C e

/-- The tensor part of an upper unipotent point, as a monoid homomorphism
to the tensor algebra. -/
def upperUnipotentTensor : U →* R :=
  (Units.coeHom R).comp (pointTensorUnit.comp (U).subtype)

local notation "T" => upperUnipotentTensor C e

theorem upperUnipotentTensor_sub_one_mem (g : U) : T g - 1 ∈ F 1 :=
  unipotent_tensor_sub_one_mem C e g

theorem upperUnipotentTensor_mem_zero (g : U) : T g ∈ F 0 := by
  have hg := upperTensorFiltration_anti C e (Nat.zero_le 1) (upperUnipotentTensor_sub_one_mem C e g)
  simpa only [sub_add_cancel] using (F 0).add_mem hg (one_mem_upperTensorFiltration C e)

theorem upperUnipotentTensor_mul_diff {d : ℕ} {a b a' b' : U}
    (ha : T a - T a' ∈ F d) (hb : T b - T b' ∈ F d) :
    (T (a * b) - T (a' * b')) - ((T a - T a') + (T b - T b')) ∈ F (d + 1) := by
  have h₁ := mul_mem_upperTensorFiltration C e ha (upperUnipotentTensor_sub_one_mem C e b)
  have h₂ := mul_mem_upperTensorFiltration C e (upperUnipotentTensor_sub_one_mem C e a') hb
  rw [Nat.add_comm 1 d] at h₂
  rw [map_mul, map_mul, show T a * T b - T a' * T b' -
    ((T a - T a') + (T b - T b')) =
    (T a - T a') * (T b - 1) + (T a' - 1) * (T b - T b') by noncomm_ring]
  exact (F (d + 1)).add_mem h₁ h₂

theorem upperUnipotentTensor_inv_diff {d : ℕ} {a b : U} (h : T a - T b ∈ F d) :
    T a⁻¹ - T b⁻¹ + (T a - T b) ∈ F (d + 1) := by
  have hleft : T a⁻¹ * T a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hright : T b * T b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv : T a⁻¹ - T b⁻¹ ∈ F d := by
    have hdiff : T a⁻¹ - T b⁻¹ = -(T a⁻¹ * (T a - T b) * T b⁻¹) := by
      calc
        T a⁻¹ - T b⁻¹ = -((T a⁻¹ * T a) * T b⁻¹ - T a⁻¹ * (T b * T b⁻¹)) := by
          rw [hleft, hright, one_mul, mul_one, neg_sub]
        _ = _ := by noncomm_ring
    rw [hdiff]
    have hmem := mul_mem_upperTensorFiltration C e (upperUnipotentTensor_mem_zero C e a⁻¹) h
    simp only [zero_add] at hmem
    simpa only [add_zero] using
      (F (d + 0)).neg_mem (mul_mem_upperTensorFiltration C e hmem
        (upperUnipotentTensor_mem_zero C e b⁻¹))
  have hmul := upperUnipotentTensor_mul_diff C e hinv h
  rw [inv_mul_cancel, inv_mul_cancel, sub_self, zero_sub] at hmul
  exact (F (d + 1)).neg_mem_iff.mp hmul

variable [CharZero S] (hn : 0 < n)

local notation "ca" => upperUnipotentCayley C e hn

private theorem mem_of_two_smul {d : ℕ} {x : R} (h : (2 : S) • x ∈ F d) : x ∈ F d := by
  have h' := (F d).smul_mem (2 : S)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := S)), one_smul] at h'

private theorem cayley_diff_error {d : ℕ} {x y : V}
    (hg : T (ca x) - T (ca y) ∈ F d) (hx : (x : R) - (y : R) ∈ F d) :
    T (ca x) - T (ca y) - (2 : S) • ((x : R) - (y : R)) ∈ F (d + 1) := by
  let a := T (ca x)
  let b := T (ca y)
  have hrelx : a - a * (x : R) = 1 + (x : R) := by
    have h := upperUnipotentCayley_relation C e hn x
    change a * (1 - (x : R)) = 1 + (x : R) at h
    simpa only [mul_sub, mul_one] using h
  have hrely : b - b * (y : R) = 1 + (y : R) := by
    have h := upperUnipotentCayley_relation C e hn y
    change b * (1 - (y : R)) = 1 + (y : R) at h
    simpa only [mul_sub, mul_one] using h
  have hab : a - b - ((x : R) - (y : R)) = a * (x : R) - b * (y : R) := by
    calc
      a - b - ((x : R) - (y : R)) =
          (a - a * (x : R) - (b - b * (y : R)) - ((x : R) - (y : R))) +
          (a * (x : R) - b * (y : R)) := by abel
      _ = _ := by rw [hrelx, hrely]; abel
  have herror : a - b - (2 : S) • ((x : R) - (y : R)) =
      (b - 1) * ((x : R) - (y : R)) + (a - b) * (x : R) := by
    rw [two_smul, ← sub_sub, hab]
    noncomm_ring
  change a - b - (2 : S) • ((x : R) - (y : R)) ∈ F (d + 1)
  rw [herror]
  have h₁ := mul_mem_upperTensorFiltration C e (upperUnipotentTensor_sub_one_mem C e (ca y)) hx
  rw [Nat.add_comm 1 d] at h₁
  exact (F (d + 1)).add_mem h₁
    (mul_mem_upperTensorFiltration C e hg ((mem_upperSkewTensor_iff C e).mp x.2).1)

/-- Two Cayley tensors agree below a degree exactly when their skew coordinates do. -/
theorem upperUnipotentCayley_diff_mem_iff (d : ℕ) (x y : V) :
    T (ca x) - T (ca y) ∈ F d ↔ (x : R) - (y : R) ∈ F d := by
  induction d with
  | zero =>
    exact ⟨fun _ => (F 0).sub_mem
      (upperTensorFiltration_anti C e (Nat.zero_le 1) ((mem_upperSkewTensor_iff C e).mp x.2).1)
      (upperTensorFiltration_anti C e (Nat.zero_le 1) ((mem_upperSkewTensor_iff C e).mp y.2).1),
      fun _ => (F 0).sub_mem (upperUnipotentTensor_mem_zero C e (ca x))
        (upperUnipotentTensor_mem_zero C e (ca y))⟩
  | succ d ih =>
    constructor
    · intro hg
      have hgd := upperTensorFiltration_anti C e (Nat.le_succ d) hg
      have he := cayley_diff_error C e hn hgd (ih.mp hgd)
      apply mem_of_two_smul C e
      simpa only [sub_sub_cancel] using (F (d + 1)).sub_mem hg he
    · intro hx
      have hxd := upperTensorFiltration_anti C e (Nat.le_succ d) hx
      have he := cayley_diff_error C e hn (ih.mpr hxd) hxd
      simpa only [sub_add_cancel] using (F (d + 1)).add_mem he ((F (d + 1)).smul_mem (2 : S) hx)

/-- The degree-`d` part of a Cayley tensor difference is twice the difference
in its skew coordinates. -/
theorem upperUnipotentCayley_diff_mod {d : ℕ} {x y : V}
    (h : (x : R) - (y : R) ∈ F d) :
    T (ca x) - T (ca y) - (2 : S) • ((x : R) - (y : R)) ∈ F (d + 1) :=
  cayley_diff_error C e hn ((upperUnipotentCayley_diff_mem_iff C e hn d x y).mpr h) h

/-- Recover the inverse Cayley difference in degree `d` from the tensor difference. -/
theorem upperUnipotentCayley_symm_diff_mod {d : ℕ} {g h : U} {z : R}
    (hz : z ∈ F d) (hgz : T g - T h - (2 : S) • z ∈ F (d + 1)) :
    ((ca).symm g : R) - ((ca).symm h : R) - z ∈ F (d + 1) := by
  let x := (ca).symm g
  let y := (ca).symm h
  have hgh : T g - T h ∈ F d := by
    simpa only [sub_add_cancel] using (F d).add_mem
      (upperTensorFiltration_anti C e (Nat.le_succ d) hgz) ((F d).smul_mem (2 : S) hz)
  have hxy : (x : R) - (y : R) ∈ F d := by
    apply (upperUnipotentCayley_diff_mem_iff C e hn d x y).mp
    simpa only [x, y, Equiv.apply_symm_apply] using hgh
  have herror := upperUnipotentCayley_diff_mod C e hn hxy
  simp only [x, y, Equiv.apply_symm_apply] at herror
  change (x : R) - (y : R) - z ∈ F (d + 1)
  apply mem_of_two_smul C e
  have he : (2 : S) • ((x : R) - (y : R) - z) =
      (T g - T h - (2 : S) • z) - (T g - T h - (2 : S) • ((x : R) - (y : R))) := by
    rw [smul_sub]
    abel
  rw [he]
  exact (F (d + 1)).sub_mem hgz herror

end Langlands.Shimura.KottwitzLocal
