# The Lie algebra, exponential charts and Cartan eigenspaces of a linear real reductive group

Module `Langlands.Representation.RealReductive.LieAlgebra`, namespace
`Langlands.RealReductive`. For a linear real reductive group
`R : RealReductiveGroup 𝔸 G` (module `Langlands.Representation.RealReductive.Basic`), the
module defines a normed-algebra structure on `𝔸` inducing its module topology, the real
Lie algebra `R.lieAlgebra` of `G`, the exponential charts and the exponential map of `G`,
the differential `X ↦ -X†` of the Cartan involution with its eigenspaces, the complexified
Lie algebra, its complex Lie subalgebra `𝔨` and the centre of its universal enveloping
algebra. Every structure is a definition, not an instance; install one with `letI`.

## Source

Wallach, *Real Reductive Groups I* (1988), §2.1.1, printed p. 42: "We will identify the
Lie algebra of `G` with that of `G_ℝ`. Thus we can define on `𝔤`, the Lie algebra of `G`,
an involutive automorphism, `θ`, given by `θ(X) = -X*`. This automorphism is usually
called a Cartan involution." §2.1.4, printed p. 43: for `X ∈ 𝔤`, `θ(X) = -X* ∈ 𝔤`; `𝔨` is
the `+1`-eigenspace of `θ` in `𝔤`, `𝔭` the `-1`-eigenspace, and `𝔤 = 𝔨 ⊕ 𝔭` is the Cartan
decomposition.

Here `G` is linear: `toUnits : G →* 𝔸ˣ` is a topological group embedding onto an open
subgroup of the hull, so the Lie algebra of `G` is that of its image `R.toUnits.range` in
`𝔸ˣ`, a closed subgroup (`RealReductiveGroup.isClosed_range` in `Basic`). In Wallach's
setting `G₀` is open in `G_ℝ`, so `G₀` and `G_ℝ` have the same Lie algebra. Here `hull`
takes the role of `G_ℝ`; the module defines the Lie algebra directly from the image of `G`
and states no comparison with the Lie algebra of `hull`.

## A norm inducing the module topology

The Library's linear-Lie-group results (`Langlands.LinearLieGroup.lieSubmodule`,
`isExpLieAlgebra_of_isClosed`, `IsExpLieAlgebra.chartedSpace`, …) are stated for a complete
normed real algebra. `𝔸` only carries its module topology, so the module first chooses a
norm.

- `regularMatrix 𝔸 : 𝔸 →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ` is the left regular representation
  `Algebra.leftMulMatrix` in the basis `Module.finBasis ℝ 𝔸` (`n = finrank ℝ 𝔸`).
- `regularNormedRing 𝔸`, `regularNormedAlgebra 𝔸`: the norm `‖a‖ = ‖regularMatrix 𝔸 a‖`,
  the `L^∞` operator norm of matrices (`Matrix.linftyOpNormedRing`), pulled back along the
  injective algebra map (`NormedRing.induced`), with its own metric topology.
- `topologicalSpace_eq_moduleTopology_of_normed`: on a finite-dimensional real normed
  space the norm topology is the module topology. With `eq_moduleTopology` this gives
  `topology_eq_regular`: the given topology of `𝔸` is the metric topology of
  `regularNormedRing 𝔸`.
- `moduleNormedRing 𝔸`: `regularNormedRing 𝔸` with its metric topology replaced by the
  given topology (`MetricSpace.replaceTopology`), and `moduleNormedAlgebra 𝔸` the
  corresponding normed real algebra. `moduleNormedRing_topology` (by `rfl`) records that
  its topology is the given topology of `𝔸`, so everything built from it is continuous
  for the original topology without any transport; `moduleNormedRing_norm` (by `rfl`)
  that the norm is the operator norm of `regularMatrix 𝔸 a`; and
  `moduleNormedRing_completeSpace` that `𝔸` is complete (finite dimension).

Mathlib's `NormedSpace.exp` on `𝔸` depends only on the ring and the topology, so it is the
same function for every such choice of norm.

## The Lie algebra

- `mul_sub_mul_mem_lieSubmodule`: for a closed subgroup `K` of the units of a complete
  finite-dimensional normed real algebra, `lieSubmodule K hK` is closed under
  `X Y - Y X`. Proof: by `IsExpLieAlgebra.adjoint` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar`), `c(t) = exp(tX) Y exp(-tX)`
  lies in `lieSubmodule K hK` for every `t`; `c` has derivative `X Y - Y X` at `0`, and the
  difference quotients `t⁻¹ (c(t) - c(0))` lie in the subspace, which is closed in finite
  dimension.
- `RealReductiveGroup.lieAlgebra : LieSubalgebra ℝ 𝔸`: the underlying subspace is
  `lieSubmodule R.toUnits.range R.isClosed_range` for `moduleNormedAlgebra 𝔸`
  (`lieAlgebra_toSubmodule`), and the bracket is the commutator bracket of `𝔸`
  (`LieRing.ofAssociativeRing`, a local instance of the module), closed by the previous
  lemma.
- `mem_lieAlgebra`: `X ∈ R.lieAlgebra ↔ ∀ t : ℝ, ∃ g : G, toUnits g = exp (t • X)` (values
  in `𝔸`).
- `isExpLieAlgebra`: the image of `G` has the exponential Lie algebra `R.lieAlgebra`
  (`IsExpLieAlgebra`, from `isExpLieAlgebra_of_isClosed`, the closed-subgroup theorem of
  the module `Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup`).

## Exponential charts and the exponential map

- `rangeEquiv : G ≃ₜ* R.toUnits.range`: `toUnits` onto its image, an isomorphism of
  topological groups because `toUnits` is an embedding; `coe_rangeEquiv`,
  `toUnits_rangeEquiv_symm`.
- `rangeChartedSpace`: the exponential charts `IsExpLieAlgebra.chartedSpace` of the image,
  modelled on `R.lieAlgebra`; `rangeIsManifold n` and `rangeLieGroup n` (for every
  `n : WithTop ℕ∞`) make the image a `C^n` manifold and Lie group for the model
  `𝓘(ℝ, R.lieAlgebra)` (from `IsExpLieAlgebra.isManifold` and `IsExpLieAlgebra.lieGroup`).
- `expChart g`: `rangeEquiv` (as a homeomorphism) followed by the chart of the image at
  `toUnits g`. `expChartedSpace : ChartedSpace R.lieAlgebra G` has atlas the charts
  `expChart g` and chart `expChart g` at `g`; it is a charted space for the original
  topology of `G`. `expChart_symm_apply`: the inverse of the chart at `g` is
  `X ↦ g * R.exp X`.
- `rangeEquiv_symm_trans_trans`: undoing the transport of a chart of the image gives the
  chart back. Hence the transition maps of `expChartedSpace` are the transition maps of
  the exponential charts of the image, and `isManifold n`: `G` is a `C^n` manifold for
  every `n`.
- `contMDiff_rangeEquiv_and_symm n`: `rangeEquiv` and its inverse are `C^n` for the two
  exponential atlases (in charts both are restrictions of chart maps, `contMDiffOn_chart`
  and `contMDiffOn_chart_symm`). `lieGroup n`: `G` is a `C^n` Lie group for
  `expChartedSpace`, since its multiplication and inversion are those of the image
  conjugated by `rangeEquiv`.
- `RealReductiveGroup.exp : R.lieAlgebra → G`: `rangeEquiv.symm` of the exponential
  `IsExpLieAlgebra.expG` of the image. Comparison with the ambient exponential:
  `toUnits_exp` gives `toUnits (R.exp X) = expUnit 𝔸 X`, the exponential of the units of
  `𝔸`, and `coe_toUnits_exp` its value `NormedSpace.exp X` in `𝔸`. `continuous_exp`:
  `R.exp` is continuous for the original topology of `G`.

## The Cartan involution on the Lie algebra

- `involution_apply_pow`: an algebra involution `τ` of a normed real algebra satisfies
  `τ (x ^ n) = (τ x) ^ n` (powers of `x` commute). `involution_apply_exp`: if the algebra
  is moreover complete and finite-dimensional, `τ (exp x) = exp (τ x)` (apply the
  continuous linear map `τ` to the exponential series termwise).
- `dagger_mem_lieAlgebra`: `R.lieAlgebra` is stable under `†`. If `exp (t X)` lies in the
  image of `G` for every `t`, so does `exp (t X†) = (exp (t X))†`, by `dagger_mem_range`.
- `daggerLie`: `†` restricted to `R.lieAlgebra`, a real-linear map (`coe_daggerLie`).
- `lieCartan := -daggerLie`, Wallach's `θ(X) = -X†` (`coe_lieCartan`). It is defined as a
  real-linear map; the module does not prove that it is a Lie algebra automorphism.
- `realKAlgebra : LieSubalgebra ℝ R.lieAlgebra`: the elements with `X† = -X`
  (`mem_realKAlgebra`), closed under the bracket since `(X Y - Y X)† = Y† X† - X† Y†`.
  `mem_realKAlgebra_iff_lieCartan`: it is the `+1`-eigenspace of `lieCartan`, Wallach's
  `𝔨`. The module does not prove that it is the Lie algebra of `R.maximalCompact` or of a
  compact subgroup (Wallach's 2.1.4 (1)).
- `pSpace : Submodule ℝ R.lieAlgebra`: the elements with `X† = X` (`mem_pSpace`), the
  `-1`-eigenspace of `lieCartan` (`mem_pSpace_iff_lieCartan`), Wallach's `𝔭`.
- `isCompl_realKAlgebra_pSpace`: the Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭`, as `IsCompl` of
  real subspaces of `R.lieAlgebra`: `X = (X - X†)/2 + (X + X†)/2`, and `X† = -X = X`
  forces `X = 0`.

## Complexification and the enveloping algebra

- `complexLieAlgebra := ℂ ⊗[ℝ] R.lieAlgebra` (an `abbrev`), the complex Lie algebra
  `𝔤_ℂ` by Mathlib's extension of scalars `LieAlgebra.ExtendScalars`.
- `kAlgebra : LieSubalgebra ℂ R.complexLieAlgebra`: the complex subspace
  `R.realKAlgebra.toSubmodule.baseChange ℂ` (`kAlgebra_toSubmodule`), equivalently the
  complex span of the elements `1 ⊗ X` with `X ∈ R.realKAlgebra`
  (`kAlgebra_toSubmodule_eq_span`). It is closed under the bracket because
  `⁅a ⊗ X, b ⊗ Y⁆ = a b ⊗ ⁅X, Y⁆` (`LieAlgebra.ExtendScalars.bracket_tmul`) and
  `realKAlgebra` is a Lie subalgebra.
- `envelopingCenter : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)`:
  the centre `Subalgebra.center ℂ` of Mathlib's universal enveloping algebra of
  `R.complexLieAlgebra`, Wallach's `Z(𝔤_ℂ)`.
