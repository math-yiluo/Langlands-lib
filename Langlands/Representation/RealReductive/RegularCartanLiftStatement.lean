import Langlands.Representation.RealReductive.ExponentialComparison
import Langlands.Representation.RealReductive.InnerTypeRegularCartanStatement

open scoped Manifold ContDiff Topology
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Smooth local conjugation into a Cartan at a regular element of an
inner-type real reductive group, in the exponential manifold structure. -/
def RegularCartanLiftStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : Prop :=
  letI : NormedRing A := moduleNormedRing A
  letI : NormedAlgebra ℝ A := moduleNormedAlgebra A
  letI : CompleteSpace A := moduleNormedRing_completeSpace A
  letI : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  R.IsInnerType → ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
    ∀ g : G, R.IsRegular g → (∀ Z ∈ h, R.adjoint g Z = Z) →
    ∃ X Y : G → R.lieAlgebra, X g = 0 ∧ Y g = 0 ∧
      ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ X g ∧
      ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ Y g ∧
      (∀ z, Y z ∈ h) ∧ (∀ z, ∀ Z ∈ h, R.adjoint (g * R.exp (Y z)) Z = Z) ∧
      ∀ᶠ z in 𝓝 g, R.exp (X z) * (g * R.exp (Y z)) * (R.exp (X z))⁻¹ = z

end Langlands.RealReductive
