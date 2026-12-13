import Langlands.Representation.RealReductive.WeylDiscriminantChartReductionStatement
import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

open MeasureTheory Topology Filter

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Polynomial equations and complex coordinate functions on local lifts of
products of exponentials, with a bound on the scaled complex determinant. -/
def RealReductiveGroup.HasWeylDiscriminantComplexCharts
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (h : R.IsInnerType) (d : R.IwasawaCoordinates) : Prop :=
  ∃ (E F : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : FiniteDimensional ℝ F)
    (p : E → F) (π : E → R.zeroGroup),
    (∀ l : Module.Dual ℝ F, (fun y => l (p y)) ∈ polynomialFunctions E) ∧
    ∃ (m r B : ℕ) (a : Module.Basis (Fin m) ℝ (R.zeroReductive h).lieAlgebra)
      (U : Fin r → F →ₗ[ℝ] F) (q : Fin r → F →ₗ[ℝ] (Fin m → ℂ)) (C b : ℝ),
      0 < C ∧ 0 ≤ b ∧
      ∀ (n : ℕ) (x : R.zeroGroup), R.IsRegular (x : G) → R.cartanLength (x : G) < n + 1 →
        ∃ (i : Fin r) (u : (Fin m → ℝ) → E) (s : Fin m → ℝ),
          ContDiffAt ℝ 1 u 0 ∧
          (∀ᶠ t in 𝓝 0, π (u t) = x * (R.zeroReductive h).prodExpG a t ∧ U i (p (u t)) = 0) ∧
          (∀ v, U i (fderiv ℝ p (u 0) v) = 0 → ∃ w, fderiv ℝ u 0 w = v) ∧
          (∀ j, 0 < s j) ∧ (∀ j, |Real.log (s j)| ≤ B * (n + 1 : ℝ)) ∧
          (∀ j, ‖q i (p (u 0)) j‖ ≤ s j) ∧
          let T := (q i).comp ((fderiv ℝ p (u 0)).toLinearMap.comp (fderiv ℝ u 0).toLinearMap)
          RealReductiveGroup.sphericalXi d (x : G) * (∏ j, s j) < C * (n + 1 : ℝ) ^ b *
            ‖(Matrix.of fun j l => T (Pi.single l 1) j).det‖ * Real.sqrt |R.weylDiscriminant (x : G)|

/-- Complex charts with logarithmically bounded scales suffice for the
real chart criterion for the Weyl discriminant. -/
def WeylDiscriminantComplexChartsStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] : Prop :=
  ∀ (h : R.IsInnerType) (d : R.IwasawaCoordinates), R.HasWeylDiscriminantComplexCharts h d →
    ∀ μ : Measure R.zeroGroup, μ.IsHaarMeasure → R.HasWeylDiscriminantCharts d μ

end Langlands.RealReductive
