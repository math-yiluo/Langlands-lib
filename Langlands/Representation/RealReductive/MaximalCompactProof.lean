import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.MaximalCompactStatement

/-!
# Proof of maximal compactness of the Cartan fixed subgroup

This module proves `Langlands.RealReductive.MaximalCompactStatement`: for every linear real
reductive group `R : RealReductiveGroup 𝔸 G`, the Cartan fixed subgroup `R.maximalCompact`
is a maximal compact subgroup of `G` (Wallach, *Real Reductive Groups I* (1988), 2.1.5,
printed p. 44; Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed. (2000), 0.3.3, printed p. 5).
-/

universe u v

namespace Langlands.RealReductive

open Langlands.Group.MatrixPolarCompact

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- **The Cartan fixed subgroup is maximal compact.** In the matrix realization of `G` it is
the inverse image of the orthogonal group, hence compact; and every `g : G` is `k * a` with
`k` in it and `a` positive definite, so in a compact subgroup containing it the powers of `a`
stay bounded, which forces `a = 1`. -/
theorem isMaximalCompact : Langlands.CompactIwasawa.IsMaximalCompact R.maximalCompact := by
  have hρ := R.isClosedEmbedding_matrixRealization
  rw [← R.unitarySubgroup_matrixRealization]
  refine ⟨isCompact_unitarySubgroup _ hρ, compact_overgroup_eq _ hρ.continuous hρ.injective ?_⟩
  intro g
  obtain ⟨k, a, hk, ha, rfl⟩ := R.exists_polar g
  exact ⟨k, a, by rwa [R.unitarySubgroup_matrixRealization], ha.posSemidef, rfl⟩

end RealReductiveGroup

/-- `Langlands.RealReductive.MaximalCompactStatement` holds: the Cartan fixed subgroup of every
linear real reductive group is a maximal compact subgroup. -/
theorem maximalCompactStatement : MaximalCompactStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ _ R => R.isMaximalCompact

end Langlands.RealReductive
