import Langlands.Representation.RealReductive.CompactCartan
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The component group and the compact Cartan criterion -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The identity component is normal, every component contains a point of the maximal
compact subgroup, and there are finitely many components. Passage to the identity component
preserves the compact Cartan criterion and restricts the maximal compact subgroup. -/
def CompactCartanIdentityComponentStatement : Prop :=
  let H := Subgroup.connectedComponentOfOne G
  H.Normal ∧ (∀ q : G ⧸ H, ∃ k : R.maximalCompact, ((k : G) : G ⧸ H) = q) ∧
    Finite (G ⧸ H) ∧
    (R.identityComponent.HasCompactCartan ↔ R.HasCompactCartan) ∧
    R.identityComponent.maximalCompact = R.maximalCompact.comap H.subtype

end Langlands.RealReductive
