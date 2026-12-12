import Langlands.Analysis.SumOfSquaresCovariance
import Langlands.Representation.RealReductive.CartanTestWave
import Langlands.Representation.RealReductive.SmoothTestPullbackL2

/-! # Covariance of the Cartan resolvent and wave average -/

noncomputable section

open Function Langlands.Analysis Langlands.Analysis.SumOfSquares Langlands.LinearLieGroup
  MeasureTheory
open scoped ContDiff ENNReal TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup.CasimirForm

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (B : R.CasimirForm)

/-- The sum-of-squares differential operator on the smooth test functions. -/
def sumOfSquaresTestAction : Module.End ℂ R.smoothTestFunctions :=
  R.envelopingTestAction (B.horizontalSquareSum + B.compactCasimir)

theorem sumOfSquaresTestAction_apply (f : R.smoothTestFunctions) :
    B.sumOfSquaresTestAction f = ∑ i : B.SumOfSquaresIndex,
      R.invariantTestDerivative (B.sumOfSquaresDirection i)
        (R.invariantTestDerivative (B.sumOfSquaresDirection i) f) := by
  simp only [sumOfSquaresTestAction, horizontalSquareSum, compactCasimir,
    map_add, map_sum, map_mul, invariantTestDerivative,
    Fintype.sum_sum_type, sumOfSquaresDirection, Sum.elim_inl, Sum.elim_inr,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply]

theorem sumOfSquaresTestAction_leftTranslateSmoothTest (g : G) (f : R.smoothTestFunctions) :
    B.sumOfSquaresTestAction (R.leftTranslateSmoothTest g f) =
      R.leftTranslateSmoothTest g (B.sumOfSquaresTestAction f) := by
  rw [B.sumOfSquaresTestAction_apply, B.sumOfSquaresTestAction_apply]
  change _ = (R.leftTranslateSmoothTest g).toLinearMap (∑ i : B.SumOfSquaresIndex,
    R.invariantTestDerivative (B.sumOfSquaresDirection i)
      (R.invariantTestDerivative (B.sumOfSquaresDirection i) f))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R.invariantTestDerivative_leftTranslateSmoothTest, R.invariantTestDerivative_leftTranslateSmoothTest]
  rfl

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.Regular] [μ.IsOpenPosMeasure]

local notation "H" => Lp ℂ 2 μ
local notation "D" => LinearMap.range (R.smoothTestToL2 μ)
local notation "e" => R.smoothTestL2Equiv μ
local notation "X" => B.sumOfSquaresTestDerivative μ
local notation "hD" => R.denseRange_smoothTestToL2 μ

/-- The bounded resolvent of the sum of squares in the Cartan directions. -/
def cartanTestResolvent : H →L[ℂ] H := resolvent X

/-- The vectorwise average of the Cartan wave with a constant shift `b`. -/
def cartanTestWaveAverage (b : ℝ) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) : H →L[ℂ] H :=
  ResolventWave.average (resolvent_isPositive X) (denseRange_resolvent X hD) b f hf hc

theorem sum_sumOfSquaresTestDerivative_smoothTestL2Equiv (f : R.smoothTestFunctions) :
    ∑ i, X i (X i (e f)) = e (B.sumOfSquaresTestAction f) := by
  rw [sumOfSquaresTestAction_apply]
  change _ = (e).toLinearMap (∑ i : B.SumOfSquaresIndex,
    R.invariantTestDerivative (B.sumOfSquaresDirection i)
      (R.invariantTestDerivative (B.sumOfSquaresDirection i) f))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sumOfSquaresTestDerivative, invariantTestL2Derivative_smoothTestL2Equiv]
  rfl

variable [μ.IsMulRightInvariant]

theorem cartanTestResolvent_apply_sub_sumOfSquaresTestAction (f : R.smoothTestFunctions) :
    B.cartanTestResolvent μ (R.smoothTestToL2 μ (f - B.sumOfSquaresTestAction f)) =
      R.smoothTestToL2 μ f := by
  have h := resolvent_apply_sub_sum (B.sumOfSquaresTestDerivative_skew μ) (e f)
  rw [B.sum_sumOfSquaresTestDerivative_smoothTestL2Equiv] at h
  rw [map_sub]
  exact h

theorem cartanTestResolvent_commute_of_testEquiv (U : H ≃ₗᵢ[ℂ] H)
    (T : R.smoothTestFunctions ≃ₗ[ℂ] R.smoothTestFunctions)
    (hT : ∀ f, R.smoothTestToL2 μ (T f) = U (R.smoothTestToL2 μ f))
    (hQ : ∀ f, B.sumOfSquaresTestAction (T f) = T (B.sumOfSquaresTestAction f)) :
    Commute (B.cartanTestResolvent μ) U.toLinearIsometry.toContinuousLinearMap := by
  let T' : D ≃ₗ[ℂ] D := (e).symm.trans (T.trans e)
  have hT' (f : R.smoothTestFunctions) : T' (e f) = e (T f) := by
    simp [T']
  apply resolvent_commute_of_sumOfSquares X U T' _ (B.sumOfSquaresTestDerivative_skew μ)
  · intro x
    obtain ⟨f, rfl⟩ := (e).surjective x
    rw [hT', B.sum_sumOfSquaresTestDerivative_smoothTestL2Equiv,
      B.sum_sumOfSquaresTestDerivative_smoothTestL2Equiv, hQ, hT']
  · intro x
    obtain ⟨f, rfl⟩ := (e).surjective x
    rw [hT']
    exact hT f

theorem cartanTestWaveAverage_commute_of_testEquiv (U : H ≃ₗᵢ[ℂ] H)
    (T : R.smoothTestFunctions ≃ₗ[ℂ] R.smoothTestFunctions)
    (hT : ∀ f, R.smoothTestToL2 μ (T f) = U (R.smoothTestToL2 μ f))
    (hQ : ∀ f, B.sumOfSquaresTestAction (T f) = T (B.sumOfSquaresTestAction f))
    (b : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Commute (B.cartanTestWaveAverage μ b f hf hc) U.toLinearIsometry.toContinuousLinearMap :=
  ResolventWave.average_commute _ _ b hf hc
    (B.cartanTestResolvent_commute_of_testEquiv μ U T hT hQ)

variable [μ.IsMulLeftInvariant]

theorem cartanTestResolvent_commute_leftTranslate (g : G) :
    Commute (B.cartanTestResolvent μ) (leftTranslateL2 μ g).toLinearIsometry.toContinuousLinearMap :=
  B.cartanTestResolvent_commute_of_testEquiv μ (leftTranslateL2 μ g) (R.leftTranslateSmoothTest g)
    (R.smoothTestToL2_leftTranslateSmoothTest μ g) (B.sumOfSquaresTestAction_leftTranslateSmoothTest g)

theorem cartanTestWaveAverage_commute_leftTranslate (g : G) (b : ℝ)
    {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Commute (B.cartanTestWaveAverage μ b f hf hc)
      (leftTranslateL2 μ g).toLinearIsometry.toContinuousLinearMap :=
  ResolventWave.average_commute _ _ b hf hc (B.cartanTestResolvent_commute_leftTranslate μ g)

end Langlands.RealReductive.RealReductiveGroup.CasimirForm
