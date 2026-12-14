import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealization

/-! # The twisted point of a semilinear similitude -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
local notation "τ" => U.frobenius.restrictScalars ℚ
local notation "R" => D.rationalInvolution
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "sτ" => AlgebraInvolution.changeCoefficients (A := A) (τ).toAlgHom

/-- A Frobenius operator written in coordinates for the Harris form.
The scalar is recorded on the inverse side as in `virtualPhi`. -/
structure PeriodOperator (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L K) τ₀)) (U : FrobeniusExtension.{0} p r) where
  op : (U.field.Carrier ⊗[ℚ] A) →+ (U.field.Carrier ⊗[ℚ] A)
  bijective : Function.Bijective op
  semi : ∀ (a : U.field.Carrier) x, op (a • x) = U.frobenius a • op x
  left : ∀ (a : A) x, op ((1 ⊗ₜ[ℚ] a) * x) = (1 ⊗ₜ[ℚ] a) * op x
  scalar : U.field.Carrierˣ
  pairing : ∀ x y, scalar.val * D.harrisHodgePELFormBaseChange C _ (op x) (op y) =
    U.frobenius (D.harrisHodgePELFormBaseChange C _ x y)

namespace PeriodOperator
variable (f : PeriodOperator C U)

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
private theorem coeff_surjective : Function.Surjective (sτ) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | tmul a b =>
    obtain ⟨a,rfl⟩ := (τ).surjective a
    exact ⟨a ⊗ₜ[ℚ] b, rfl⟩

omit [IsScalarTower ℚ K A] in
private theorem coeff_form (x y : V) : (H) ((sτ) x) ((sτ) y) = (τ) ((H) x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul c d =>
      rw [AlgebraInvolution.changeCoefficients_tmul, AlgebraInvolution.changeCoefficients_tmul,
        D.harrisHodgePELFormBaseChange_tmul, D.harrisHodgePELFormBaseChange_tmul,
        map_mul, map_mul, AlgEquiv.commutes]
      rfl

omit [IsScalarTower ℚ K A] in
theorem factor (x : V) : f.op x = (sτ) x * f.op 1 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_mul]
  | tmul a b =>
    have he := f.left b 1
    rw [mul_one] at he
    rw [AlgebraInvolution.changeCoefficients_tmul,
      show a ⊗ₜ[ℚ] b = a • ((1 : J) ⊗ₜ[ℚ] b) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
      f.semi, he, ← smul_mul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl

omit [IsScalarTower ℚ K A] in
theorem isUnit : IsUnit (f.op 1) := by
  apply IsUnit.isUnit_iff_mulRight_bijective.mpr
  constructor
  · intro x y h
    obtain ⟨x,rfl⟩ := coeff_surjective x
    obtain ⟨y,rfl⟩ := coeff_surjective y
    have he : f.op x = f.op y := by rw [f.factor x, f.factor y]; exact h
    rw [f.bijective.1 he]
  · intro y
    obtain ⟨x,rfl⟩ := f.bijective.2 y
    exact ⟨(sτ) x, (f.factor x).symm⟩

omit [IsScalarTower ℚ K A] in
theorem adjoint : f.op 1 * (R).baseChange J (f.op 1) = algebraMap J V (↑f.scalar⁻¹ : J) := by
  apply sub_eq_zero.mp
  apply (D.harrisHodgePELFormBaseChange_nondegenerate C J).1
  intro y
  obtain ⟨y,rfl⟩ := coeff_surjective y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, D.harrisHodgePELFormBaseChange_right,
    AlgebraInvolution.apply_apply, ← f.factor, Algebra.algebraMap_eq_smul_one,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply f.scalar.isUnit.mul_left_cancel
  rw [f.pairing, ← mul_assoc, Units.mul_inv, one_mul]
  have h := (coeff_form (C := C) (U := U) 1 y).symm
  rw [map_one (sτ)] at h
  exact h

/-- The twisted entry is the inverse of the right multiplication factor. -/
def point : (R).Points J :=
  (⟨(f.isUnit.unit, f.scalar⁻¹), (((R).baseChange J).mem_similitudes_iff _).mpr f.adjoint⟩ :
    (R).Points J)⁻¹

omit [IsScalarTower ℚ K A] in
theorem point_multiplier : f.point.val.2 = f.scalar := by
  change (f.scalar⁻¹)⁻¹ = _
  rw [inv_inv]

omit [IsScalarTower ℚ K A] in
theorem point_phi (x : V) : virtualPhi U f.point x = f.op x := by
  unfold virtualPhi point
  rw [inv_inv]
  exact (f.factor x).symm

end PeriodOperator
end Langlands.Shimura.PEL.KottwitzPointCount
