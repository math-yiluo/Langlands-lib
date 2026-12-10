import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.CompactCartanSplitCenter

/-! # The norm-one slice in the presence of a compact Cartan subalgebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The norm-one slice of a connected group with a compact Cartan is canonically isomorphic
to the group by inclusion. -/
def compactCartanFullSliceEquiv [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔱 : R.IsCompactCartan 𝔱) : R.zeroGroup ≃ₜ* G :=
  R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)

end Langlands.RealReductive.RealReductiveGroup
