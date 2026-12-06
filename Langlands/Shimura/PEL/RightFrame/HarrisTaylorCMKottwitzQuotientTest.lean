import Langlands.Global.AdelicGroupNormOneFunctorial
import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide

/-! # The test on the quotient by positive real scalars

On a rational orbit, the positive scalar of the real component is recovered
from the inverse square root of the finite idelic norm of the multiplier.
Split-centre equivariance thus gives a single test on the quotient that
restricts to the prescribed test on each rational orbit.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open Langlands.Global KottwitzReal
open scoped NNReal

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

private def finiteMultiplierNorm : σ.FiniteAdelicPoints →ₜ* ℝ≥0ˣ :=
  (IdeleAbsoluteValue.finite ℚ).comp
    { toMonoidHom := AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ)
      continuous_toFun := AlgebraInvolution.Points.continuous_multiplier σ (FiniteAdeles ℚ) }

private theorem finiteMultiplierNorm_pos (g : σ.FiniteAdelicPoints) :
    0 < ((finiteMultiplierNorm σ g : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (finiteMultiplierNorm σ g).ne_zero)

/-- Inverse square root of the finite idelic absolute value of the multiplier, as a positive
real scalar. -/
def finiteScale : σ.FiniteAdelicPoints →* positiveRealScalars where
  toFun g :=
    let h := Real.sqrt_pos.2 (inv_pos.mpr (finiteMultiplierNorm_pos σ g))
    ⟨Units.mk0 _ h.ne', h⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change √((((finiteMultiplierNorm σ 1 : ℝ≥0) : ℝ))⁻¹) = 1
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change √((((finiteMultiplierNorm σ (g * h) : ℝ≥0) : ℝ))⁻¹) =
      √((((finiteMultiplierNorm σ g : ℝ≥0) : ℝ))⁻¹) *
        √((((finiteMultiplierNorm σ h : ℝ≥0) : ℝ))⁻¹)
    rw [map_mul, Units.val_mul, NNReal.coe_mul, mul_inv, Real.sqrt_mul]
    exact (inv_pos.mpr (finiteMultiplierNorm_pos σ g)).le

/-- The real scale of a rational point agrees with the finite scale of its diagonal image
by the product formula for the rational multiplier. -/
theorem finiteScale_diagonal (γ : σ.similitudes) :
    (finiteScale σ (σ.finiteAdelicDiagonal γ)).1 = scale σ (σ.diagonalPoints ℝ γ) := by
  apply Units.ext
  change √(((IdeleAbsoluteValue.finiteValue ℚ
    (AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ) (σ.finiteAdelicDiagonal γ))) : ℝ)⁻¹) =
      √|(multiplier σ (σ.diagonalPoints ℝ γ) : ℝ)|
  rw [IdeleAbsoluteValue.finiteValue_eq_norm, AlgebraInvolution.finiteAdelicDiagonal,
    AlgebraInvolution.diagonalPoints_multiplier]
  change √(‖algebraMap ℚ (FiniteAdeles ℚ) (σ.multiplier γ : ℚ)‖⁻¹) =
    √|(AlgebraInvolution.Points.multiplier σ ℝ (σ.diagonalPoints ℝ γ) : ℝ)|
  rw [NumberField.FiniteAdeleRing.coe_norm_eq_inv_abs_norm (σ.multiplier γ).ne_zero,
    _root_.Algebra.norm_self, Rat.cast_inv, inv_inv, AlgebraInvolution.diagonalPoints_multiplier]
  simp [Rat.cast_abs]

/-- The finite scale is trivial on compact subgroups. -/
theorem finiteScale_eq_one_of_mem_compact (J : Subgroup σ.FiniteAdelicPoints)
    (hJ : IsCompact (J : Set σ.FiniteAdelicPoints)) {g : σ.FiniteAdelicPoints} (hg : g ∈ J) :
    finiteScale σ g = 1 := by
  have h := continuousMonoidHom_eq_one_on_compactSubgroup (finiteMultiplierNorm σ) J hJ hg
  apply Subtype.ext
  apply Units.ext
  change √((((finiteMultiplierNorm σ g : ℝ≥0) : ℝ))⁻¹) = 1
  simp [h]

/-- The coefficient of the finite test coming from split-centre equivariance. -/
def finiteScaleCharacter (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) :
    σ.FiniteAdelicPoints →* ℂˣ :=
  let j : positiveRealScalars →* Subgroup.center (σ.Points ℝ) :=
    { toFun := fun r => scalarCentral σ r.val
      map_one' := Subtype.ext (map_one (scalarPoint σ))
      map_mul' := fun r s => Subtype.ext (map_mul (scalarPoint σ) r.val s.val) }
  χ.comp (j.comp (finiteScale σ))

/-- With the split-centre character transferred to the finite factor, the quotient test on a
rational conjugacy orbit agrees pointwise with the original orbit test. -/
theorem orbitTest_eq_of_splitCentre
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (fInf : σ.Points ℝ → ℂ)
    (hfInf : ∀ (r : positiveRealScalars) (g : σ.Points ℝ),
      fInf (scalarPoint σ r.1 * g) = (χ (scalarCentral σ r.1) : ℂ) * fInf g)
    (φ : σ.FiniteAdelicPoints → ℂ) (γ : σ.similitudes) (g : QuotientPoints σ) :
    let w := g⁻¹ * rationalPoint σ γ * g
    orbitTest σ fInf φ γ w =
      fInf w.1.val * ((finiteScaleCharacter σ χ w.2 : ℂ) * φ w.2) := by
  intro w
  have hw : finiteScale σ w.2 = finiteScale σ (σ.finiteAdelicDiagonal γ) := by
    change finiteScale σ (g.2⁻¹ * σ.finiteAdelicDiagonal γ * g.2) = _
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_cancel_comm_assoc]
  let a : positiveRealScalars := ⟨scale σ (σ.diagonalPoints ℝ γ),
    scale_mem_positiveRealScalars σ _⟩
  have ha : finiteScale σ w.2 = a := hw.trans (Subtype.ext (finiteScale_diagonal σ γ))
  change fInf (scalarPoint σ a.1 * w.1.val) * φ w.2 =
    fInf w.1.val * ((χ (scalarCentral σ (finiteScale σ w.2).1) : ℂ) * φ w.2)
  rw [ha, hfInf, mul_left_comm, mul_assoc]

end Langlands.Shimura.KottwitzGlobal
