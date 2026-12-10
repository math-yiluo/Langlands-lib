import Langlands.Representation.RealReductive.CompactCartan

/-! # Exponentials in a compact Cartan subgroup -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every element of the compact Cartan subgroup is an exponential of a
vector in its Cartan subalgebra. The subgroup is taken in the identity component. -/
def CompactCartanExponentialStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    ∀ b : R.compactCartanSubgroup 𝔱, ∃ X : 𝔱, R.exp (X : R.lieAlgebra) = (b : G)

end Langlands.RealReductive
