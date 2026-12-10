import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement

/-! # Lifting compact Cartan subalgebras through the derived projection -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- In the compact-centre product, the inverse image of a compact Cartan subalgebra
of the derived Lie algebra under the projection is a compact Cartan subalgebra. -/
def CompactCentreDerivedCartanStatement (P : CompactCentreDerivedProduct R) : Prop :=
  ∀ 𝔟 : LieSubalgebra ℝ P.derivedGroup.lieAlgebra,
    P.derivedGroup.IsCompactCartan 𝔟 → R.IsCompactCartan (𝔟.comap P.lieProjection)

end Langlands.RealReductive
