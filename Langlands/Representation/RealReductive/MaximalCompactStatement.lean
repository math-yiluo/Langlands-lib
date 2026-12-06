import Langlands.Representation.RealReductive.Basic
import Langlands.Global.InfinitePlaceLeviIwasawaBaseChange

/-!
# Maximal compactness of the Cartan fixed subgroup

For a linear real reductive group `R : RealReductiveGroup 𝔸 G`, the subgroup
`R.maximalCompact = {g ∈ G : (toUnits g)† ⁻¹ = toUnits g}` fixed by the Cartan
involution `θ(g) = (g†)⁻¹` is a maximal compact subgroup of `G`: it is compact, and
every compact subgroup of `G` containing it is equal to it.

Sources: N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, 2.1.5,
printed p. 44 (`K₀ = {g ∈ G₀ : θ(g) = g} = G₀ ∩ O(n)` is compact, and
`K₀ × 𝔭 → G₀`, `(k, X) ↦ k exp X`, is a diffeomorphism); A. Borel and N. Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
2nd ed., AMS, 2000, 0.3.3, printed p. 5 (the fixed point set of a Cartan involution is
a maximal compact subgroup).
-/

universe u v

namespace Langlands.RealReductive

/-- The fixed subgroup `K = {g : θ g = g}` of the Cartan involution `θ(g) = (g†)⁻¹` of
every linear real reductive group `G` is a maximal compact subgroup: it is compact, and
every compact subgroup of `G` containing it equals it (Wallach 1988, 2.1.5, printed
p. 44; Borel–Wallach 2000, 0.3.3, printed p. 5). -/
def MaximalCompactStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    Langlands.CompactIwasawa.IsMaximalCompact R.maximalCompact

end Langlands.RealReductive
