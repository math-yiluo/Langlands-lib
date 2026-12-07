import Langlands.Representation.RealReductive.LieAlgebra
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The Cartan decomposition of a linear real reductive group

Following Wallach, *Real Reductive Groups I* (1988), Lemma 2.1.5 (printed p. 44) and
Theorem 2.1.8(1) (printed p. 46), for a linear real reductive group
`R : RealReductiveGroup 𝔸 G` with Cartan fixed subgroup `K = R.maximalCompact` and
`-1`-eigenspace `𝔭 = R.pSpace` of the Cartan involution on `R.lieAlgebra`, the map

`K × 𝔭 → G`, `(k, X) ↦ k exp X`

is a homeomorphism and a diffeomorphism. This module defines the data needed to state this:

* `RealReductiveGroup.isClosed_maximalCompact`: `K` is closed in `G`;
* `RealReductiveGroup.compactToUnits`: the realization `K → G → 𝔸ˣ` of `K`, a closed
  embedding (`isClosedEmbedding_compactToUnits`);
* `RealReductiveGroup.compactLieAlgebra`: the Lie algebra
  `{X ∈ 𝔸 | exp (t X) ∈ toUnits K for every real t}` of the closed subgroup `toUnits K` of
  `𝔸ˣ` (`Langlands.LinearLieGroup.lieSubmodule`);
* `RealReductiveGroup.compactChartedSpace`: the exponential charts of the closed subgroup `K`,
  modelled on `compactLieAlgebra`, transported from those of `toUnits K`
  (`Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed`);
* `RealReductiveGroup.cartanMap`: the map `(k, X) ↦ k exp X`, where `exp` is
  `RealReductiveGroup.exp` applied to `X` through the inclusion `𝔭 ⊆ R.lieAlgebra`;

and states `CartanDecompositionStatement`. This module does not prove the statement, and
does not prove that `compactLieAlgebra` is the `+1`-eigenspace `R.realKAlgebra`.
-/

noncomputable section

open scoped Manifold ContDiff Topology

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

include R in
/-- `G` is Hausdorff: it embeds in the units of the normed algebra `𝔸`. -/
protected theorem t2Space : T2Space G := by
  let := moduleNormedRing 𝔸
  exact R.isEmbedding.t2Space

/-- The Cartan fixed subgroup `K = {g | θ g = g}` is closed in `G`. -/
theorem isClosed_maximalCompact : IsClosed (R.maximalCompact : Set G) := by
  have := R.t2Space
  exact isClosed_eq R.continuous_cartan continuous_id

/-- The linear realization `K → G → 𝔸ˣ` of the Cartan fixed subgroup `K`. -/
def compactToUnits : R.maximalCompact →* 𝔸ˣ :=
  R.toUnits.comp R.maximalCompact.subtype

@[simp] theorem compactToUnits_apply (k : R.maximalCompact) :
    R.compactToUnits k = R.toUnits k :=
  rfl

/-- The realization of `K` in `𝔸ˣ` is a closed embedding (`K` with the subgroup topology). -/
theorem isClosedEmbedding_compactToUnits : Topology.IsClosedEmbedding R.compactToUnits :=
  R.isClosedEmbedding.comp R.isClosed_maximalCompact.isClosedEmbedding_subtypeVal

/-- The image of `K` in `𝔸ˣ` is closed. -/
theorem isClosed_compactToUnits_range : IsClosed (R.compactToUnits.range : Set 𝔸ˣ) := by
  rw [MonoidHom.coe_range]
  exact R.isClosedEmbedding_compactToUnits.isClosed_range

/-- **The Lie algebra of the closed subgroup `K`**: the real subspace
`{X ∈ 𝔸 | exp (t X) ∈ toUnits K for every real t}` of `𝔸`
(`Langlands.LinearLieGroup.lieSubmodule` of the image of `K` in `𝔸ˣ`, for the norm
`moduleNormedRing`). -/
def compactLieAlgebra : Submodule ℝ 𝔸 :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  lieSubmodule R.compactToUnits.range R.isClosed_compactToUnits_range

/-- **The exponential charts of the closed subgroup `K`**: the exponential charts
`IsExpLieAlgebra.chartedSpace` of the image of `K` in `𝔸ˣ`, modelled on
`compactLieAlgebra` (`Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed`), transported to
`K` by the homeomorphism `K ≃ₜ toUnits K`. The chart at `k` has inverse `X ↦ k exp X`. A
definition, not an instance. -/
@[instance_reducible]
def compactChartedSpace : ChartedSpace R.compactLieAlgebra R.maximalCompact :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  haveI := moduleNormedRing_completeSpace 𝔸
  @Homeomorph.chartedSpace _ _ _ _ _ _
    (isExpLieAlgebra_of_isClosed _ R.isClosed_compactToUnits_range).chartedSpace
    (rangeHomeomorph R.isClosedEmbedding_compactToUnits).toHomeomorph.symm

/-- **The Cartan map** `K × 𝔭 → G`, `(k, X) ↦ k exp X`, with `exp = R.exp` applied to `X`
through the inclusion `𝔭 ⊆ R.lieAlgebra` (Wallach 1988, Lemma 2.1.5, printed p. 44). -/
def cartanMap (x : R.maximalCompact × R.pSpace) : G :=
  (x.1 : G) * R.exp (x.2 : R.lieAlgebra)

@[simp] theorem cartanMap_apply (k : R.maximalCompact) (X : R.pSpace) :
    R.cartanMap (k, X) = (k : G) * R.exp (X : R.lieAlgebra) :=
  rfl

end RealReductiveGroup

/-- **The Cartan decomposition of a linear real reductive group** (Wallach 1988,
Lemma 2.1.5, printed p. 44, and Theorem 2.1.8(1), printed p. 46). For every linear real
reductive group `R : RealReductiveGroup 𝔸 G`, with Cartan fixed subgroup
`K = R.maximalCompact` and `-1`-eigenspace `𝔭 = R.pSpace` of the Cartan involution on
`R.lieAlgebra`, the map `K × 𝔭 → G`, `(k, X) ↦ k exp X` (`RealReductiveGroup.cartanMap`)

* is a homeomorphism, for the subgroup topology on `K` and the subspace topology on `𝔭`;
* is a smooth (`C^∞`) diffeomorphism, for the exponential charts `R.expChartedSpace` of `G`
  (modelled on `R.lieAlgebra`), the exponential charts `R.compactChartedSpace` of the closed
  subgroup `K` (modelled on `R.compactLieAlgebra`) and the vector space charts of `𝔭`.

The norms on the model spaces are those induced by `moduleNormedRing 𝔸`, whose topology is
the given topology of `𝔸`. -/
def CartanDecompositionStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := R.compactChartedSpace
    (∃ Φ : (R.maximalCompact × R.pSpace) ≃ₜ G, ⇑Φ = R.cartanMap) ∧
      ∃ Ψ : Diffeomorph (𝓘(ℝ, R.compactLieAlgebra).prod 𝓘(ℝ, R.pSpace)) 𝓘(ℝ, R.lieAlgebra)
          (R.maximalCompact × R.pSpace) G ∞,
        ⇑Ψ = R.cartanMap

end Langlands.RealReductive
