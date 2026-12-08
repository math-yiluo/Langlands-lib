import Langlands.Shimura.PEL.HarrisRealUnipotentChart

/-! # Multiplication and conjugation in the real unipotent exponential chart -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A (r + 2))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 2) Φ)

local notation "B" => ℝ ⊗[ℚ] A
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => harrisRealIsotropicLineStabilizer D C (Nat.succ_pos r)
local notation "π" => harrisRealParabolicProjection D C
local notation "N" => (harrisRealParabolicProjection D C).ker
local notation "𝔫" => harrisRealWittPositive D C
local notation "expN" => harrisRealUnipotentExp D C

private local instance : TopologicalSpace B := moduleTopology ℝ B

private theorem expN_mul_formula (X Y : 𝔫) :
    D.realExp C ((X + Y + (1 / 2 : ℝ) • ⁅X, Y⁆).val : B) =
      D.realExp C (X.val : B) * D.realExp C (Y.val : B) := by
  let x := (X.val : B)
  let y := (Y.val : B)
  let z := x * y - y * x
  have h (U V W : 𝔫) := harrisRealWittPositive_triple_eq_zero D C U V W
  have hzx : z * x = 0 := by
    change (x * y - y * x) * x = 0
    rw [sub_mul, h X Y X, h Y X X, sub_zero]
  have hzy : z * y = 0 := by
    change (x * y - y * x) * y = 0
    rw [sub_mul, h X Y Y, h Y X Y, sub_zero]
  have hxz : x * z = 0 := by
    change x * (x * y - y * x) = 0
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h X X Y, h X Y X, sub_zero]
  have hyz : y * z = 0 := by
    change y * (x * y - y * x) = 0
    rw [mul_sub, ← mul_assoc, ← mul_assoc, h Y X Y, h Y Y X, sub_zero]
  have hzz : z * z = 0 := by
    change z * (x * y - y * x) = 0
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hzx, hzy, zero_mul, zero_mul, sub_zero]
  have hsq : (x + y + (1 / 2 : ℝ) • z) ^ 2 = (x + y) ^ 2 := by
    simp only [pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      hzx, hzy, hxz, hyz, hzz, smul_zero, add_zero]
  rw [harrisRealExp_wittPositive D C (X + Y + (1 / 2 : ℝ) • ⁅X, Y⁆),
    harrisRealExp_wittPositive D C X, harrisRealExp_wittPositive D C Y]
  change 1 + (x + y + (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • (x + y + (1 / 2 : ℝ) • z)^2 =
    (1 + x + (1 / 2 : ℝ) • x^2) * (1 + y + (1 / 2 : ℝ) • y^2)
  rw [hsq]
  simp only [z, pow_two, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    mul_one, one_mul, ← mul_assoc, x, y, h, smul_zero, add_zero, smul_sub]
  module

/-- In exponential coordinates, multiplication is the degree-two
Baker–Campbell–Hausdorff law. -/
theorem harrisRealUnipotentExp_mul (X Y : 𝔫) :
    expN (X + Y + (1 / 2 : ℝ) • ⁅X, Y⁆) = expN X * expN Y := by
  apply Subtype.ext
  apply Subtype.ext
  apply (D.rationalInvolution.baseChange ℝ).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  exact expN_mul_formula D C X Y

@[simp] theorem harrisRealUnipotentExp_zero : expN 0 = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply (D.rationalInvolution.baseChange ℝ).underlyingUnit_injective D.injective_algebraMap_real
  apply Units.ext
  change D.realExp C ((0 : 𝔫).val : B) = 1
  rw [harrisRealExp_wittPositive D C (0 : 𝔫)]
  simp

@[simp] theorem harrisRealUnipotentExp_neg (X : 𝔫) : expN (-X) = (expN X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← harrisRealUnipotentExp_mul D C]
  simp

/-- Every bracket of positive Witt directions commutes with the positive Lie algebra. -/
theorem harrisRealWittPositive_lie_mem_center (X Y : 𝔫) :
    ⁅X, Y⁆ ∈ LieAlgebra.center ℝ (𝔫 : Type _) := by
  change ∀ Z : 𝔫, ⁅Z, ⁅X, Y⁆⁆ = 0
  intro Z
  apply Subtype.ext
  apply Subtype.ext
  change (Z.val : B) * ((X.val : B) * (Y.val : B) - (Y.val : B) * (X.val : B)) -
    ((X.val : B) * (Y.val : B) - (Y.val : B) * (X.val : B)) * (Z.val : B) = 0
  simp only [mul_sub, sub_mul, ← mul_assoc, harrisRealWittPositive_triple_eq_zero D C, sub_zero]

/-- Conjugation of the real parabolic projection kernel by a parabolic point. -/
def harrisRealUnipotentConj (p : P) (u : N) : N :=
  ⟨p * u.val * p⁻¹, by
    change π (p * u.val * p⁻¹) = 1
    simp [show π u.val = 1 from u.property]⟩

@[simp] theorem harrisRealUnipotentConj_inv_apply (p : P) (u : N) :
    harrisRealUnipotentConj D C p⁻¹ (harrisRealUnipotentConj D C p u) = u := by
  apply Subtype.ext
  change p⁻¹ * (p * u.val * p⁻¹) * (p⁻¹)⁻¹ = u.val
  group

private def unitConjAlgHom (u : Bˣ) : B →ₐ[ℝ] B where
  toFun x := (u : B) * x * (↑u⁻¹ : B)
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_assoc, ← mul_assoc (↑u⁻¹ : B) (u : B), Units.inv_mul, one_mul]
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul]
  commutes' c := by rw [← Algebra.commutes c (u : B), mul_assoc, Units.mul_inv, mul_one]

private theorem unipotentAd_formula (p : P) (X : 𝔫) :
    (((expN).symm (harrisRealUnipotentConj D C p (expN X))).val : B) =
      unitConjAlgHom (p.val.val.1) (X.val : B) := by
  let q := unitConjAlgHom (p.val.val.1)
  have hunit :
      ((harrisRealUnipotentConj D C p (expN X)).val.val.val.1 : B) =
        q (((expN X).val.val.val.1 : B)) := rfl
  rw [harrisRealUnipotentExp_symm_val, hunit]
  change
    (q ((expN X).val.val.val.1 : B) - 1) -
        (1 / 2 : ℝ) • (q ((expN X).val.val.val.1 : B) - 1) ^ 2 =
      q (X.val : B)
  rw [← map_one q, ← map_sub, ← map_pow, ← map_smul, ← map_sub]
  exact congrArg q (by
    simpa only [Homeomorph.symm_apply_apply] using (harrisRealUnipotentExp_symm_val D C (expN X)).symm)

/-- The action of parabolic conjugation on the positive Lie algebra. -/
def harrisRealUnipotentAd (p : P) : 𝔫 ≃ₗ[ℝ] 𝔫 where
  toFun X := (expN).symm (harrisRealUnipotentConj D C p (expN X))
  invFun X := (expN).symm (harrisRealUnipotentConj D C p⁻¹ (expN X))
  left_inv X := by simp
  right_inv X := by
    simpa using congrArg (expN).symm (harrisRealUnipotentConj_inv_apply D C p⁻¹ (expN X))
  map_add' X Y := by
    apply Subtype.ext
    apply Subtype.ext
    change (((expN).symm (harrisRealUnipotentConj D C p (expN (X + Y)))).val : B) = _
    rw [unipotentAd_formula]
    change unitConjAlgHom p.val.val.1 ((X.val : B) + (Y.val : B)) = _ + _
    rw [map_add, unipotentAd_formula, unipotentAd_formula]
  map_smul' c X := by
    apply Subtype.ext
    apply Subtype.ext
    change (((expN).symm (harrisRealUnipotentConj D C p (expN (c • X)))).val : B) = _
    rw [unipotentAd_formula]
    change unitConjAlgHom p.val.val.1 (c • (X.val : B)) = c • _
    rw [map_smul, unipotentAd_formula]

theorem harrisRealUnipotentAd_val (p : P) (X : 𝔫) :
    ((harrisRealUnipotentAd D C p X).val : B) =
      (p.val.val.1 : B) * (X.val : B) * (↑p.val.val.1⁻¹ : B) :=
  unipotentAd_formula D C p X

@[simp] theorem harrisRealUnipotentExp_ad (p : P) (X : 𝔫) :
    expN (harrisRealUnipotentAd D C p X) = harrisRealUnipotentConj D C p (expN X) :=
  (expN).apply_symm_apply _

/-- On the positive Lie algebra the Lang map for `p` is its linear displacement
plus a central quadratic term. -/
theorem harrisRealUnipotentExp_displacement (p : P) (X : 𝔫) :
    expN (X - harrisRealUnipotentAd D C p⁻¹ X -
      (1 / 2 : ℝ) • ⁅harrisRealUnipotentAd D C p⁻¹ X, X⁆) =
      harrisRealUnipotentConj D C p⁻¹ ((expN X)⁻¹) * expN X := by
  rw [show X - harrisRealUnipotentAd D C p⁻¹ X -
      (1 / 2 : ℝ) • ⁅harrisRealUnipotentAd D C p⁻¹ X, X⁆ =
      -harrisRealUnipotentAd D C p⁻¹ X + X +
        (1 / 2 : ℝ) • ⁅-harrisRealUnipotentAd D C p⁻¹ X, X⁆ by
    rw [neg_lie, smul_neg]; abel]
  rw [harrisRealUnipotentExp_mul, harrisRealUnipotentExp_neg, harrisRealUnipotentExp_ad]
  apply congrArg (· * expN X)
  apply Subtype.ext
  change (p⁻¹ * (expN X).val * (p⁻¹)⁻¹)⁻¹ = p⁻¹ * ((expN X).val)⁻¹ * (p⁻¹)⁻¹
  group

end Langlands.Shimura.KottwitzReal
