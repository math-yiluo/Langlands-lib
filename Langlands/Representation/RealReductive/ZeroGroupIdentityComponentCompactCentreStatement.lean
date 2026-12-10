import Langlands.Representation.RealReductive.CompactCartan

/-! # The centre of the identity component of the norm-one group -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- For a linear real reductive group of inner type, the identity component of its
norm-one subgroup has compact centre. -/
def ZeroGroupIdentityComponentCompactCentreStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType →
    let H := Subgroup.connectedComponentOfOne R.zeroGroup
    IsCompact (Subgroup.center H : Set H)

end Langlands.RealReductive
