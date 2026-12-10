import Langlands.Representation.RealReductive.HarishChandraParameter

/-! # Root regularity and the adjoint kernel -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The kernel of the adjoint of a root-regular Cartan element is the Cartan. -/
def CartanRootRegularityStatement (R : RealReductiveGroup A G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCartanSubalgebra 𝔱 →
    ∀ X : 𝔱, R.IsRegularElement 𝔱 X →
      LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra)) = 𝔱.toSubmodule

end Langlands.RealReductive
