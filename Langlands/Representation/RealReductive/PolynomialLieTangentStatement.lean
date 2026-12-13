import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.Analysis.Calculus.FDeriv.Basic

open Langlands.LinearLieGroup

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Finitely many polynomials vanishing on the matrix realization cut out the
translated Lie algebra by their differentials at every group element. -/
def PolynomialLieTangentStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  letI := moduleNormedRing A
  letI := moduleNormedAlgebra A
  ∃ s : Finset (A → ℝ), (∀ p ∈ s, p ∈ polynomialFunctions A) ∧
    (∀ g : G, ∀ p ∈ s, p (R.toUnits g) = 0) ∧
    ∀ (g : G) (v : A), (∀ p ∈ s, fderiv ℝ p (R.toUnits g : A) v = 0) ↔
      ((R.toUnits g)⁻¹ : Aˣ).val * v ∈ R.lieAlgebra

end Langlands.RealReductive
