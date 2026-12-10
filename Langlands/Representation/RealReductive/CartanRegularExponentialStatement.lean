import Langlands.Representation.RealReductive.CartanExponentialRegularity

/-! # The Weyl discriminant along Cartan exponentials -/

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The first Weyl coefficient occurring on the identity component is the one at
the Lie algebra rank. Every Cartan direction with Engel subalgebra equal to the
Cartan exponentiates to regular elements at sufficiently small nonzero times. -/
def CartanRegularExponentialStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  (∀ g : G, R.weylDiscriminant g =
    R.weylDiscriminantCoefficients g (LieAlgebra.rank ℝ R.lieAlgebra)) ∧
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCartanSubalgebra 𝔱 →
    ∀ X ∈ R.cartanRegularElements 𝔱,
      ∀ᶠ t : ℝ in 𝓝[≠] 0, R.IsRegular (R.exp (t • X))

end Langlands.RealReductive
