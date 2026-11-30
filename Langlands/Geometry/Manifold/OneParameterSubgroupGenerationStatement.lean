import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Connected.Basic

/-! # Generation of the identity component by one-parameter subgroups -/

universe u v

open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Geometry.Manifold

/-- In a real Lie group modelled on a finite-dimensional normed space, the subgroup generated
by the values of the smooth one-parameter subgroups is the connected component of the
identity. -/
def OneParameterSubgroupGenerationStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type v) [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G],
    ((Subgroup.closure {g : G | ∃ c : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c ∧
        (∀ s t, c (s + t) = c s * c t) ∧ c 1 = g} : Subgroup G) : Set G) =
      connectedComponent (1 : G)

end Langlands.Geometry.Manifold
