import Langlands.Representation.RealReductive.Basic

/-!
# Compact subgroups are conjugate into `K`

Every compact subgroup of a linear real reductive group `G` is conjugate to a subgroup of the
maximal compact subgroup `K` of the Cartan involution `θ(g) = (g†)⁻¹`.
-/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Compact subgroups are conjugate into `K`.** For every compact subgroup `H` of `G` there is
`x ∈ G` with `x⁻¹ H x ⊆ K`.

This is É. Cartan's theorem: `H` acts by isometries on the symmetric space `G/K`, a complete
metric space of non-positive curvature, and has a fixed point `x K` there (Cartan's fixed point
theorem); then `x⁻¹ H x` fixes the base point, that is, lies in `K` (Helgason 2001, Chapter I,
Theorem 13.5, and Chapter VI, Theorem 2.1; Mostow 1955, Theorem 3.1). -/
def CompactSubgroupConjugateStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ H : Subgroup G, IsCompact (H : Set G) →
    ∃ x : G, ∀ h ∈ H, x⁻¹ * h * x ∈ R.maximalCompact

end Langlands.RealReductive
