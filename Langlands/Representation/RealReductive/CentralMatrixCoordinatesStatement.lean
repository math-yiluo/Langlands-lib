import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.LinearAlgebra.TensorProduct.Lift

open Module
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Matrix entries whose left-translated differentials on the complex center
are scalar multiples of fixed weights separating that center. In each column
one entry can be bounded below using an entry of the inverse. -/
def CentralMatrixCoordinatesStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  let L := R.complexLieAlgebra
  let n := finrank ℂ (ℂ ⊗[ℝ] A)
  let ι := Fin n
  ∃ (φ : ι → ι → A →ₗ[ℝ] ℂ) (μ : ι → Dual ℂ L),
    (∀ Z ∈ LieAlgebra.center ℂ L, (∀ j, μ j Z = 0) → Z = 0) ∧
    (∀ i j (a : A), ∀ Z ∈ LieAlgebra.center ℂ L,
      ((φ i j).comp ((LinearMap.mulLeft ℝ a).comp R.lieAlgebra.toSubmodule.subtype)).liftBaseChange
        ℂ Z = φ i j a * μ j Z) ∧
    ∀ (g : Aˣ) (j : ι), ∃ i, 1 ≤ (n : ℝ) * ‖φ j i (g⁻¹).val‖ * ‖φ i j g.val‖

end Langlands.RealReductive
