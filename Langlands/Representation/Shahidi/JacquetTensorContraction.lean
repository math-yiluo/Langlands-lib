import Langlands.Representation.Shahidi.LeviJacquetIntegral
import Langlands.Representation.Shahidi.TensorBridge

/-!
# Tensor contraction for nested Jacquet integrals

The other inducing functional contracts the coefficient tensor to an inner
section. Applying stabilization to that section computes the inner integral
with the tensor of the stabilized functional and the other inducing form.
-/

open MeasureTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis

universe uF uV uW

section Tensor

variable {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Contract the second inducing factor against its functional. -/
def pairTensorContractRight (ℓ : W →ₗ[ℂ] ℂ) :
    PiTensorProduct ℂ (pairCarrier V W) →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp
    ((TensorProduct.map LinearMap.id ℓ).comp (pairTensorEquiv V W).toLinearMap)

/-- Contract the first inducing factor against its functional. -/
def pairTensorContractLeft (ℓ : V →ₗ[ℂ] ℂ) :
    PiTensorProduct ℂ (pairCarrier V W) →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap.comp
    ((TensorProduct.map ℓ LinearMap.id).comp (pairTensorEquiv V W).toLinearMap)

@[simp]
theorem pairTensorContractRight_pairTensor (ℓ : W →ₗ[ℂ] ℂ) (v : V) (w : W) :
    pairTensorContractRight ℓ (pairTensor v w) = ℓ w • v := by
  simp [pairTensorContractRight]

@[simp]
theorem pairTensorContractLeft_pairTensor (ℓ : V →ₗ[ℂ] ℂ) (v : V) (w : W) :
    pairTensorContractLeft ℓ (pairTensor v w) = ℓ v • w := by
  simp [pairTensorContractLeft]

theorem pairFunctional_eq_contractRight (ℓV : V →ₗ[ℂ] ℂ) (ℓW : W →ₗ[ℂ] ℂ)
    (x : PiTensorProduct ℂ (pairCarrier V W)) :
    pairFunctional ℓV ℓW x = ℓV (pairTensorContractRight ℓW x) := by
  obtain ⟨y, rfl⟩ := (pairTensorEquiv V W).symm.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul v w =>
    simp [mul_comm (ℓV v) (ℓW w)]
  | add y z hy hz => simp only [map_add, hy, hz]

theorem pairFunctional_eq_contractLeft (ℓV : V →ₗ[ℂ] ℂ) (ℓW : W →ₗ[ℂ] ℂ)
    (x : PiTensorProduct ℂ (pairCarrier V W)) :
    pairFunctional ℓV ℓW x = ℓW (pairTensorContractLeft ℓV x) := by
  obtain ⟨y, rfl⟩ := (pairTensorEquiv V W).symm.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul v w => simp
  | add y z hy hz => simp only [map_add, hy, hz]

end Tensor

section Stabilization

variable {F : Type uF} [Field F] [TopologicalSpace F] [MeasurableSpace F]
variable {m n : ℕ} (ψ : UnitaryAdditiveCharacter F)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {U W : Type uW} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
variable {ℓ : V →ₗ[ℂ] ℂ} {J : U →ₗ[ℂ] ℂ}
variable {ev : GeneralLinear (m + 1 + (n + 1)) F → U →ₗ[ℂ] V}
variable {μ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F)}

/-- Stabilizing in the first factor of an outer coefficient tensor amounts to
applying the stabilized functional in that factor. -/
theorem hasLeviJacquetIntegral_pairTensorContractRight
    (hJ : ∀ v, HasLeviJacquetIntegral m n ψ ℓ μ (fun g => ev g v) (J v))
    (ℓW : W →ₗ[ℂ] ℂ) (x : PiTensorProduct ℂ (pairCarrier U W)) (κ : ℂ) :
    HasActionStableIntegral (upperUnipotent (n + 1) F × upperUnipotent (m + 1) F) μ
      (fun z => κ * intertwiningJacquetKernel m n ψ z *
        pairFunctional (ℓ.comp (ev (blockWeyl (m + 1) (n + 1) F *
          intertwiningUnipotent (m + 1) (n + 1) F z))) ℓW x)
      (κ * pairFunctional J ℓW x) := by
  rw [pairFunctional_eq_contractRight]
  apply HasActionStableIntegral.congr
    (HasActionStableIntegral.smul (hJ (pairTensorContractRight ℓW x)) κ)
  intro z
  rw [pairFunctional_eq_contractRight]
  simp only [Pi.smul_apply, jacquetIntegrand_apply, LinearMap.comp_apply, smul_eq_mul, mul_assoc]

/-- Stabilizing in the second factor of an outer coefficient tensor amounts to
applying the stabilized functional in that factor. -/
theorem hasLeviJacquetIntegral_pairTensorContractLeft
    (hJ : ∀ v, HasLeviJacquetIntegral m n ψ ℓ μ (fun g => ev g v) (J v))
    (ℓW : W →ₗ[ℂ] ℂ) (x : PiTensorProduct ℂ (pairCarrier W U)) (κ : ℂ) :
    HasActionStableIntegral (upperUnipotent (n + 1) F × upperUnipotent (m + 1) F) μ
      (fun z => κ * intertwiningJacquetKernel m n ψ z *
        pairFunctional ℓW (ℓ.comp (ev (blockWeyl (m + 1) (n + 1) F *
          intertwiningUnipotent (m + 1) (n + 1) F z))) x)
      (κ * pairFunctional ℓW J x) := by
  rw [pairFunctional_eq_contractLeft]
  apply HasActionStableIntegral.congr
    (HasActionStableIntegral.smul (hJ (pairTensorContractLeft ℓW x)) κ)
  intro z
  rw [pairFunctional_eq_contractLeft]
  simp only [Pi.smul_apply, jacquetIntegrand_apply, LinearMap.comp_apply, smul_eq_mul, mul_assoc]

end Stabilization

end Langlands.Shahidi
