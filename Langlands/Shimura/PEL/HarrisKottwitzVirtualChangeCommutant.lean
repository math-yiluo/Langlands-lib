import Langlands.Shimura.PEL.HarrisKottwitzVirtualCorrection
import Langlands.Shimura.PEL.HarrisKottwitzRegularTriples
import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Quadratic norm coordinates for a regular virtual change -/

noncomputable section

open NumberField Langlands.CentralSimple
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ}


/-- The involution on the generated field as a rational algebra homomorphism. -/
def VirtualChange.conjugation (D : CentralSimpleUnitaryData E K A n)
    (γ : D.rationalInvolution.similitudes) (hD : D.IsDivision) :
    letI := D.similitudeSubfieldField γ hD
    D.similitudeSubfield γ →ₐ[ℚ] D.similitudeSubfield γ := by
  letI := D.similitudeSubfieldField γ hD
  letI := D.similitudeSubfieldBaseAlgebra γ
  let c := D.similitudeSubfieldInvolution γ hD
  exact RingHom.toRatAlgHom
    { toFun := c
      map_zero' := c.toLinearMap.map_zero
      map_add' := c.toLinearMap.map_add
      map_one' := c.map_one'
      map_mul' := fun x y => (c.map_mul' x y).trans (mul_comm _ _) }

/-- In the regular division case, every witness of local equivalence can be
replaced by one in the tensor extension of the generated field. -/
def HarrisKottwitzVirtualChangeCommutantStatement
    {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    (γ : D.rationalInvolution.similitudes) (hD : D.IsDivision) : Prop :=
  letI := D.similitudeSubfieldField γ hD
  IsRegularRational D γ → ∀ (F : Type) [Field F] [Algebra ℚ F]
    (b b' : VirtualChange (D := D) γ), b.Equivalent F b' →
    ∃ (a : Fˣ) (z : (F ⊗[ℚ] D.similitudeSubfield γ)ˣ),
      (1 : F) ⊗ₜ[ℚ] b'.val.val = (a : F) • (((1 : F) ⊗ₜ[ℚ] b.val.val) *
        Algebra.TensorProduct.map (AlgHom.id F F) (VirtualChange.conjugation D γ hD) z.val * z.val)

end Langlands.Shimura.PEL.KottwitzPointCount
