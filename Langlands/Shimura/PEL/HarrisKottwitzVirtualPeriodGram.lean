import Langlands.Shimura.PEL.HarrisHodgeInput
import Langlands.Shimura.PEL.HarrisTaylorCMPeriodSign
noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
namespace VirtualForms
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open HarrisTaylorCMWeilLevel.InitialPolarization
open Langlands.AbelianScheme Langlands.Shimura.RegularHodge

variable {M : Type} [Field M] [CharZero M]

/-- Extend the rational period pairing to the tensor product formed with the
specified rational algebra structure on the field. -/
def periodGram (J : Type) [Field J] [CharZero J] (alg : Algebra ℚ M)
    (β : LinearMap.BilinForm ℚ M) : LinearMap.BilinForm J (J ⊗[ℚ] M) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  exact β.baseChange J

theorem periodGram_tmul (J : Type) [Field J] [CharZero J] (alg : Algebra ℚ M)
    (β : LinearMap.BilinForm ℚ M) (x y : M) :
    periodGram J alg β (1 ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y) = algebraMap ℚ J (β x y) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  change β.baseChange J (1 ⊗ₜ[ℚ] x) (1 ⊗ₜ[ℚ] y) = _
  rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def, one_mul, mul_one]

local notation "P" => D.harrisHodgePELForm C
omit [IsScalarTower ℚ K A] in
/-- The row of the averaged period pairing recovers the translated Hodge form. -/
theorem cm_period_row {N : Type} [Field N] [NumberField N] [IsCMField N]
    (i : N →+* A) (hi : ∀ x, i (IsCMField.complexConj N x) = D.involution (i x))
    (a : A) (ψ : LinearMap.BilinForm ℚ N) (H : CMTraceBasis N) (c b : N)
    (hrow : ∀ x, averageForm ψ H 1 (c * (x * b)) = P a (a * i x)) (x y : N) :
    averageForm ψ H x (y * (c * b)) = P (a * i x) (a * i y) := by
  have he (z : N) : averageForm ψ H 1 (c * b * z) = P a (a * i z) := by
    rw [mul_assoc, mul_comm b, hrow]
  rw [mul_comm y]
  change averageTwist ψ H (c * b) x y = _
  rw [averageForm_row, he, mul_comm (IsCMField.complexConj N x), map_mul i, hi,
    D.harrisHodgePELForm_right, mul_assoc]

variable (J : Type) [Field J] [CharZero J] (alg : Algebra ℚ M)
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "V" => J ⊗[ℚ] A
local notation "T" => J ⊗[ℚ] M
omit [IsScalarTower ℚ K A] in
private theorem periodGram_diagonal (i : M →+* A) (a : A) (β : LinearMap.BilinForm ℚ M) (m : M)
    (h : ∀ x y, β x (y * m) = P (a * i x) (a * i y)) (j : T →ₐ[J] V)
    (hj : ∀ r x, j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] i x) (x y : T) :
    H ((1 ⊗ₜ[ℚ] a) * j x) ((1 ⊗ₜ[ℚ] a) * j y) =
      periodGram J alg β x (y * (1 ⊗ₜ[ℚ] m)) := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  change _ = β.baseChange J x (y * (1 ⊗ₜ[ℚ] m))
  induction x using TensorProduct.inductionOn with
  | add x z ih iz => simp only [map_add, mul_add, LinearMap.add_apply, ih, iz]
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y z ih iz => simp only [map_add, mul_add, add_mul, ih, iz]
    | tmul s y =>
      rw [hj, hj, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, mul_one,
        D.harrisHodgePELFormBaseChange_tmul, LinearMap.BilinForm.baseChange_tmul, h,
        Algebra.smul_def]

omit [IsScalarTower ℚ K A] in
/-- Returning the frame contributes the factor `z` on the second input of the
period pairing, in addition to the multiplier in the rational row. -/
theorem periodGram_returned (i : M →+* A) (a : A) (β : LinearMap.BilinForm ℚ M) (m : M)
    (h : ∀ x y, β x (y * m) = P (a * i x) (a * i y)) (j : T →ₐ[J] V)
    (hj : ∀ r x, j (r ⊗ₜ[ℚ] x) = r ⊗ₜ[ℚ] i x) (u : V) (z : T)
    (hz : j z = u * D.rationalInvolution.baseChange J u) (x y : T) :
    H ((1 ⊗ₜ[ℚ] a) * j x * u) ((1 ⊗ₜ[ℚ] a) * j y * u) =
      periodGram J alg β x (y * (z * (1 ⊗ₜ[ℚ] m))) := by
  rw [← mul_assoc y, ← periodGram_diagonal D C J alg i a β m h j hj,
    D.harrisHodgePELFormBaseChange_right, map_mul j, hz, mul_assoc, mul_assoc]

end VirtualForms
end Langlands.Shimura.PEL.KottwitzPointCount
