import Langlands.Representation.RealReductive.CuspidalCartanMoment

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-- The cusp space of a full group of inner type without compact Cartan subalgebras is zero. -/
def CuspidalVanishingStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  (¬ ∃ 𝔱 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔱) →
    ∀ f : G → ℂ, R.IsFullGroupCuspForm f → f = 0

end Langlands.RealReductive
