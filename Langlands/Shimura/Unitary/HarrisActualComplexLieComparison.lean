import Langlands.Shimura.Unitary.HarrisComplexLieSplitting
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule
import Langlands.Shimura.Unitary.SimilitudeLieChart

/-! # Comparison of the two complex Lie charts for the Harris group -/

noncomputable section

open Algebra NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "ν₀" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "B" => (ℂ ⊗[ℚ] A)
local notation "b" => D.totallyRealBasis

omit [NumberField E] [IsScalarTower E F A] [IsScalarTower ℚ E A] in
include D in
/-- Scalar injection into the directly complexified rational algebra. -/
theorem injective_algebraMap_complexDirect : Function.Injective (algebraMap ℂ B) := by
  have : IsSimpleRing A := D.simple
  exact Algebra.TensorProduct.includeLeft_injective (S := ℂ) (algebraMap ℚ A).injective

omit [IsScalarTower E F A] in
private theorem realLieToComplex_add_involution (X : D.realLieAlgebra) :
    D.realLieToComplex X + (σ).baseChange ℂ (D.realLieToComplex X) =
      algebraMap ℂ B ((ν₀ X : ℝ) : ℂ) := by
  let e := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  change changeCoefficients e (X.val : ℝ ⊗[ℚ] A) +
    (σ).baseChange ℂ (changeCoefficients e (X.val : ℝ ⊗[ℚ] A)) = _
  rw [← changeCoefficients_involution, ← map_add,
    ((σ).baseChange ℝ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X,
    changeCoefficients_scalar]
  rfl

/-- The chart obtained by complexifying the real Lie algebra agrees with
the chart obtained by splitting the complex similitude algebra directly. -/
def ComplexLieChartComparisonStatement : Prop :=
  ∀ X : D.complexLieAlgebra,
    D.complexLieChartEquiv C X =
      C.harrisComplexLieEquiv (b) D.injective_algebraMap_complexDirect (D.complexLieHom X)

theorem complexLieChartComparison : ComplexLieChartComparisonStatement D C := by
  intro X
  induction X using TensorProduct.inductionOn with
  | add X Y hX hY => simp only [map_add, hX, hY]
  | tmul z X =>
    rw [D.complexLieChartEquiv_tmul]
    apply HarrisLieAlgebra.ext
    · change z • ((ν₀ X : ℝ) : ℂ) =
        (C.harrisComplexLieEquiv (b) D.injective_algebraMap_complexDirect
          (D.complexLieHom (z ⊗ₜ[ℝ] X))).factor
      rw [HarrisSignatureCharts.harrisComplexLieEquiv_factor]
      symm
      apply ((σ).baseChange ℂ).lieMultiplier_eq D.injective_algebraMap_complexDirect
      rw [D.complexLieHom_coe, D.complexLieLinear_tmul, ((σ).baseChange ℂ).apply_smul,
        ← smul_add, realLieToComplex_add_involution]
      simp [Algebra.smul_def]
    · funext τ
      change z • D.realMatrixEquiv C X.val τ =
        (C.harrisComplexLieEquiv (b) D.injective_algebraMap_complexDirect
          (D.complexLieHom (z ⊗ₜ[ℝ] X))).matrices τ
      rw [HarrisSignatureCharts.harrisComplexLieEquiv_matrices,
        D.complexLieHom_coe, D.complexLieLinear_tmul, map_smul]
      change z • D.realMatrixEquiv C X.val τ =
        z • ((C.scalarMatrixEquiv (b) ℂ (D.realLieToComplex X) τ).1)
      exact congrArg (z • ·) (C.scalarMatrixEquiv_changeCoefficients_real (b) X.val τ).symm

/-- The point over the complex dual numbers corresponding to a vector in
the complexification of the actual real Lie algebra. -/
def complexLieTangentPoint (X : D.complexLieAlgebra) : (σ).Points (DualRing ℂ) :=
  let Y := D.complexLieHom X
  let hA := D.injective_algebraMap_complexDirect
  (σ).tangentPoint Y.val (((σ).baseChange ℂ).lieMultiplier hA Y)
    (((σ).baseChange ℂ).add_apply_eq_lieMultiplier hA Y)

theorem scalarGroupSplitting_complexLieTangentPoint_matrix
    (X : D.complexLieAlgebra) (τ : E →+* ℝ) :
    ((C.scalarGroupSplitting (b) (DualRing ℂ) (D.complexLieTangentPoint X)).1 τ :
      Matrix (Fin n) (Fin n) (DualRing ℂ)) =
      1 + (DualRing.eps : DualRing ℂ) • ((D.complexLieChartEquiv C X).matrices τ).map
        (algebraMap ℂ (DualRing ℂ)) := by
  rw [complexLieTangentPoint, C.scalarGroupSplitting_tangentPoint_matrix,
    D.complexLieChartComparison C X, C.harrisComplexLieEquiv_matrices]

theorem scalarGroupSplitting_complexLieTangentPoint_multiplier
    (X : D.complexLieAlgebra) :
    ((C.scalarGroupSplitting (b) (DualRing ℂ) (D.complexLieTangentPoint X)).2 : DualRing ℂ) =
      1 + (D.complexLieChartEquiv C X).factor • DualRing.eps := by
  rw [complexLieTangentPoint, C.scalarGroupSplitting_tangentPoint_multiplier,
    D.complexLieChartComparison C X, C.harrisComplexLieEquiv_factor]

end Langlands.Shimura.CentralSimpleUnitaryData
