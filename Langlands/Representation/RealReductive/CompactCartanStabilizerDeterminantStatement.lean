import Langlands.Representation.RealReductive.HarishChandraParameter

/-! # The determinant on a compact Cartan at a regular stabilizer -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In the identity component, an adjoint map preserving a compact Cartan and fixing a
root-regular element of it has positive determinant on the Cartan. -/
def CompactCartanStabilizerDeterminantStatement (R : RealReductiveGroup A G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    ∀ X : 𝔱, R.IsRegularElement 𝔱 X →
      ∀ g : G, g ∈ Subgroup.connectedComponentOfOne G →
        ∀ hg : ∀ Y ∈ 𝔱.toSubmodule, R.adjoint g Y ∈ 𝔱.toSubmodule,
          R.adjoint g (X : R.lieAlgebra) = X →
            0 < LinearMap.det ((R.adjoint g).toLinearMap.restrict hg)

end Langlands.RealReductive
