import Langlands.Representation.RealReductive.RegularFlagLiftStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

open Langlands.LinearLieGroup Module Langlands.RealReductive.AdjointEnd
open scoped Manifold ContDiff
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Products of exponentials in the group, the matrix realization and the
complex adjoint realization, with the tangent in the matrix realization. -/
def ProductExponentialTangentStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  letI := moduleNormedRing A
  letI := moduleNormedAlgebra A
  letI := moduleNormedRing_completeSpace A
  letI : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  let E := Module.End ℂ R.complexLieAlgebra
  ∀ (m : ℕ) (a : Basis (Fin m) ℝ R.lieAlgebra) (g : G),
    let γ := fun t => g * R.prodExpG a t
    let x := fun t => (R.toUnits (γ t)).val
    let y := fun t => (R.complexAdjointUnits (γ t)).val
    ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, R.lieAlgebra) 1 γ ∧
    ContDiff ℝ 1 x ∧ ContDiff ℝ 1 (y : _ → E) ∧
    ∀ v, fderiv ℝ x 0 v = (R.toUnits g).val * (a.equivFun.symm v : A)

end Langlands.RealReductive
