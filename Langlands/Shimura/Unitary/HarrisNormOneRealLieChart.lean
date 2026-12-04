import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Langlands.Shimura.Unitary.SimilitudeLieChart

/-! # The real matrix chart on the norm-one Lie algebra -/

noncomputable section

open NumberField Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "M" => I → Matrix (Fin n) (Fin n) ℂ
local notation "R" => (ℝ ⊗[ℚ] A)
local notation "ν" => (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "e" => D.realMatrixEquiv C
local notation "𝔲" => HarrisUnitaryLieModel n I d

local instance : Fintype I := Fintype.ofFinite I

private def realLieKernelChart : LinearMap.ker ν →ₗ[ℝ] 𝔲 where
  toFun x := ⟨e ((x : D.realLieAlgebra) : R),
    (mem_harrisUnitaryLieModel_iff (X := _)).mpr (by
      have h := (D.rationalInvolution.baseChange ℝ).add_apply_eq_lieMultiplier
        D.injective_algebraMap_real x.val
      rw [LinearMap.mem_ker.mp x.property, map_zero] at h
      apply eq_neg_of_add_eq_zero_right
      rw [← D.realMatrixEquiv_involution C, ← map_add, h, map_zero])⟩
  map_add' x y := Subtype.ext (map_add e (x.val : R) (y.val : R))
  map_smul' t x := Subtype.ext ((e).toLinearMap.map_smul t (x.val : R))

/-- In the real matrix chart the multiplier kernel is precisely the Lie model
of the actual norm-one group. -/
def normOneRealLieChart : LinearMap.ker ν ≃ₗ[ℝ] 𝔲 :=
  LinearEquiv.ofBijective (realLieKernelChart D C) ⟨by
    intro x y he
    exact Subtype.ext (Subtype.ext ((e).injective (congrArg Subtype.val he))), by
    intro Y
    let X : R := (e).symm (Y : M)
    have hX : X + (D.rationalInvolution.baseChange ℝ) X = algebraMap ℝ R 0 := by
      apply (e).injective
      rw [map_add, D.realMatrixEquiv_involution C, AlgEquiv.apply_symm_apply, map_zero, map_zero,
        (mem_harrisUnitaryLieModel_iff (X := (Y : M))).mp Y.property, add_neg_cancel]
    let X' : D.realLieAlgebra := ⟨X, 0, hX⟩
    have hν : ν X' = 0 := (D.rationalInvolution.baseChange ℝ).lieMultiplier_eq
      D.injective_algebraMap_real X' hX
    exact ⟨⟨X', LinearMap.mem_ker.mpr hν⟩, Subtype.ext ((e).apply_symm_apply _)⟩⟩

theorem normOneRealLieChart_apply_coe (X : LinearMap.ker ν) :
    (D.normOneRealLieChart C X : M) = e (X.val : R) := rfl

/-- The chart's complexified inclusion agrees with the real norm-one direction. -/
theorem normOneRealLieChart_complexInclusion (X : LinearMap.ker ν) :
    D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X.val) =
      harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (D.normOneRealLieChart C X : M)) := by
  rw [D.complexLieChartEquiv_tmul C, one_smul, LinearMap.mem_ker.mp X.property, Complex.ofReal_zero,
    D.normOneRealLieChart_apply_coe C]
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData
