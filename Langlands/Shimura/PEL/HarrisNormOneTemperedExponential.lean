import Langlands.Shimura.PEL.HarrisKottwitzNormOneExponential
import Langlands.Shimura.PEL.HarrisNormOneTemperedPullback
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Langlands.Shimura.Unitary.SimilitudeLieChart

/-! # The real exponential under norm-one normalization -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "ν" => ((D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real)

/-- Subtracting half the multiplier differential as a scalar projects a real
similitude direction onto the multiplier kernel. -/
def multiplierKernelDirection (X : D.realLieAlgebra) : LinearMap.ker ν := by
  let r := ν X / 2
  let Y : B := X - algebraMap ℝ B r
  have hY : Y + ((σ).baseChange ℝ) Y = algebraMap ℝ B 0 := by
    change (X : B) - algebraMap ℝ B r +
      ((σ).baseChange ℝ) ((X : B) - algebraMap ℝ B r) = _
    rw [AlgebraInvolution.apply_sub', AlgebraInvolution.apply_algebraMap, sub_add_sub_comm,
      ((σ).baseChange ℝ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X,
      ← map_add, show r + r = ν X by exact add_halves _, sub_self, map_zero]
  exact ⟨⟨Y, 0, hY⟩, LinearMap.mem_ker.mpr
    (((σ).baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real _ hY)⟩

omit [IsScalarTower E F A] in
theorem multiplierKernelDirection_coe (X : D.realLieAlgebra) :
    ((multiplierKernelDirection D X).val : B) =
      (X : B) - algebraMap ℝ B (ν X / 2) := rfl

omit [IsScalarTower E F A] in
theorem multiplierKernelDirection_smul (t : ℝ) (X : D.realLieAlgebra) :
    multiplierKernelDirection D (t • X) = t • multiplierKernelDirection D X := by
  apply Subtype.ext
  apply Subtype.ext
  change ((multiplierKernelDirection D (t • X)).val : B) =
    t • ((multiplierKernelDirection D X).val : B)
  rw [multiplierKernelDirection_coe, multiplierKernelDirection_coe, map_smul, smul_eq_mul,
    mul_div_assoc, smul_sub, _root_.map_mul, ← Algebra.smul_def]
  rfl

/-- Normalizing the real exponential is exponentiation after projecting the
infinitesimal direction onto the multiplier kernel. -/
theorem normOneProjection_pointsExp (X : D.realLieAlgebra) :
    (normOneProjection σ (D.pointsExp C X)).val =
      D.pointsExp C (multiplierKernelDirection D X).val := by
  let r := ν X / 2
  have hr : (scale σ (D.pointsExp C X) : ℝ) = Real.exp r := by
    change Real.sqrt |Real.exp (ν X)| = Real.exp r
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_half]
  have hm := LinearMap.mem_ker.mp (multiplierKernelDirection D X).property
  rw [normOneProjection_apply]
  change (scalarPoint σ (scale σ (D.pointsExp C X)))⁻¹ * D.pointsExp C X = _
  rw [← map_inv]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change algebraMap ℝ B (((scale σ (D.pointsExp C X))⁻¹ : ℝˣ) : ℝ) *
      D.realExp C X = D.realExp C ((multiplierKernelDirection D X).val : B)
    rw [Units.val_inv_eq_inv_val, hr, ← Real.exp_neg, ← D.realExp_algebraMap C,
      ← D.realExp_add_of_commute C (Algebra.commutes _ _), multiplierKernelDirection_coe,
      map_neg, sub_eq_add_neg, add_comm]
  · apply Units.ext
    change (((scale σ (D.pointsExp C X))⁻¹ : ℝˣ) : ℝ) ^ 2 * Real.exp (ν X) =
      Real.exp (ν (multiplierKernelDirection D X).val)
    rw [Units.val_inv_eq_inv_val, hr, ← Real.exp_neg, pow_two, ← Real.exp_add,
      ← Real.exp_add, hm]
    congr 1
    dsimp [r]
    ring

theorem normOneProjection_pointsExp_smul (t : ℝ) (X : D.realLieAlgebra) :
    normOneProjection σ (D.pointsExp C (t • X)) =
      normOnePointsExp D C (t • multiplierKernelDirection D X) := by
  apply Subtype.ext
  change (normOneProjection σ (D.pointsExp C (t • X))).val =
    D.pointsExp C (t • multiplierKernelDirection D X).val
  rw [normOneProjection_pointsExp, multiplierKernelDirection_smul]

/-- The complex Lie projection has the matrix coordinates of the projected
real direction on every real tensor. -/
theorem harrisUnitaryLieProjection_realTensor_matrices (X : D.realLieAlgebra) :
    (harrisUnitaryLieProjection n (E →+* ℝ)
      (D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X))).matrices =
      D.realMatrixEquiv C ((multiplierKernelDirection D X).val : B) := by
  rw [D.complexLieChartEquiv_tmul C, one_smul, multiplierKernelDirection_coe, map_sub,
    (D.realMatrixEquiv C).commutes]
  change D.realMatrixEquiv C (X : B) - ((↑(ν X) : ℂ) / 2) •
      (1 : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) =
    D.realMatrixEquiv C (X : B) - algebraMap ℝ _ (ν X / 2)
  rw [IsScalarTower.algebraMap_apply ℝ ℂ, Algebra.algebraMap_eq_smul_one]
  change _ - ((↑(ν X) : ℂ) / 2) • (1 : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) =
    _ - (↑(ν X / 2) : ℂ) • (1 : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]

end Langlands.Shimura.KottwitzReal
