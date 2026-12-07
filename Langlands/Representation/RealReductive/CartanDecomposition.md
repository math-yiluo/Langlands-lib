# The Cartan decomposition of a linear real reductive group

Module `Langlands.Representation.RealReductive.CartanDecomposition`, namespace
`Langlands.RealReductive`. The module states, and does not prove, the Cartan decomposition
`G = K exp 𝔭` of a linear real reductive group `R : RealReductiveGroup 𝔸 G` (module
`Langlands.Representation.RealReductive.Basic`): the map `K × 𝔭 → G`, `(k, X) ↦ k exp X`, is a
homeomorphism and a smooth diffeomorphism. To state it, the module gives the Cartan fixed
subgroup `K` its exponential charts as a closed subgroup.

## The statement

`Langlands.RealReductive.CartanDecompositionStatement.{u, v} : Prop` says: for every ring
`𝔸 : Type u` that is a finite-dimensional real algebra carrying its module topology
(`[Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]`),
every topological group `G : Type v` and every structure `R : RealReductiveGroup 𝔸 G`, with
the structures

```
letI := moduleNormedRing 𝔸
letI := moduleNormedAlgebra 𝔸
letI := R.expChartedSpace
letI := R.compactChartedSpace
```

installed, both

```
(∃ Φ : (R.maximalCompact × R.pSpace) ≃ₜ G, ⇑Φ = R.cartanMap)
```

and

```
∃ Ψ : Diffeomorph (𝓘(ℝ, R.compactLieAlgebra).prod 𝓘(ℝ, R.pSpace)) 𝓘(ℝ, R.lieAlgebra)
    (R.maximalCompact × R.pSpace) G ∞,
  ⇑Ψ = R.cartanMap
```

hold, where `R.cartanMap (k, X) = (k : G) * R.exp (X : R.lieAlgebra)` (`cartanMap_apply`).
The binders are exactly the parameters of `RealReductiveGroup`, so the statement covers every
linear real reductive group of `Langlands.Representation.RealReductive.Basic`, with no further
hypothesis.

The ingredients, all from the modules `Langlands.Representation.RealReductive.Basic` and
`Langlands.Representation.RealReductive.LieAlgebra` except the three marked as defined here:

- `R.maximalCompact`: the subgroup `K = {g ∈ G | θ g = g}` fixed by the Cartan involution
  `θ = R.cartan`, `toUnits (θ g) = (toUnits g)†⁻¹`.
- `R.lieAlgebra`: the Lie algebra `{X ∈ 𝔸 | exp (t X) ∈ toUnits G for every real t}` of `G`.
- `R.pSpace`: the real subspace `{X ∈ R.lieAlgebra | X† = X}`, the `-1`-eigenspace of the
  differential `X ↦ -X†` of `θ` (`RealReductiveGroup.mem_pSpace_iff_lieCartan`).
- `R.exp : R.lieAlgebra → G`: the exponential map, with
  `toUnits (R.exp X) = NormedSpace.exp X` in `𝔸` (`RealReductiveGroup.coe_toUnits_exp`).
  The map `R.cartanMap` applies it to `X ∈ 𝔭` through the inclusion `𝔭 ⊆ R.lieAlgebra`
  (the coercion of `R.pSpace : Submodule ℝ R.lieAlgebra`).
- `R.expChartedSpace`: the exponential charts of `G`, modelled on `R.lieAlgebra`; the chart at
  `g` has inverse `X ↦ g exp X` (`RealReductiveGroup.expChart_symm_apply`). For these charts
  `G` is a smooth Lie group (`RealReductiveGroup.lieGroup`).
- `R.compactLieAlgebra` (here): the Lie algebra of the closed subgroup `K`, see below.
- `R.compactChartedSpace` (here): the exponential charts of the closed subgroup `K`, modelled
  on `R.compactLieAlgebra`, see below.
- `R.cartanMap` (here): the displayed map.
- `moduleNormedRing 𝔸`, `moduleNormedAlgebra 𝔸`: the normed real algebra structure on `𝔸`
  (operator norm of the left regular representation) whose topology is, by definition, the
  given topology of `𝔸` (`moduleNormedRing_topology`, by `rfl`). The model spaces
  `R.lieAlgebra`, `R.compactLieAlgebra` and `R.pSpace` carry the norms it induces.

Topologies. `K` carries the subgroup topology of `G`, `𝔭` the subspace topology of
`R.lieAlgebra ⊆ 𝔸`, and `K × 𝔭` the product topology; the first conjunct is about these
topologies. The norm topology of each model space is its subspace topology, by the `rfl`
equation above, so the charts are compatible with these topologies.

Charts. The second conjunct uses the exponential charts on `G` and on `K` and, on `𝔭`, the
charts of a normed space (`chartedSpaceSelf`, the identity chart), combined into the product
charts on `K × 𝔭`; `∞` is smoothness (`C^∞`). The forward maps of the witnesses `Φ` and `Ψ` are
required to be the displayed map, so the statement is about that map and not about some
homeomorphism or diffeomorphism between the two spaces.

## Definitions and lemmas of the module

All in namespace `Langlands.RealReductive.RealReductiveGroup`, for `R : RealReductiveGroup 𝔸 G`.

- `t2Space : T2Space G`. Proof: `R.toUnits` is an embedding into `𝔸ˣ`, which is Hausdorff for
  the norm `moduleNormedRing 𝔸`.
- `isClosed_maximalCompact : IsClosed (R.maximalCompact : Set G)`. Proof: `K` is the equalizer
  of the continuous maps `R.cartan` (`continuous_cartan`) and the identity in the Hausdorff
  space `G`.
- `compactToUnits : R.maximalCompact →* 𝔸ˣ`: the realization `K → G → 𝔸ˣ`, the composite of
  `R.toUnits` with the inclusion of `K` (`compactToUnits_apply`, by `rfl`).
- `isClosedEmbedding_compactToUnits`: `compactToUnits` is a closed embedding, as the composite
  of the closed embedding `R.toUnits` (`RealReductiveGroup.isClosedEmbedding`) with the
  inclusion of the closed subgroup `K`; `isClosed_compactToUnits_range`: its image `toUnits K`
  is closed in `𝔸ˣ`.
- `compactLieAlgebra : Submodule ℝ 𝔸`: `Langlands.LinearLieGroup.lieSubmodule` of the closed
  subgroup `toUnits K` of `𝔸ˣ` for the norm `moduleNormedRing 𝔸`, that is,
  `{X ∈ 𝔸 | exp (t X) ∈ toUnits K for every real t}`.
- `compactChartedSpace : ChartedSpace R.compactLieAlgebra R.maximalCompact`: the exponential
  charts `IsExpLieAlgebra.chartedSpace` of `toUnits K`, which exist by the closed-subgroup
  theorem `Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed`, transported to `K` by
  `Homeomorph.chartedSpace` along the inverse of the homeomorphism
  `Langlands.LinearLieGroup.rangeHomeomorph : K ≃ₜ* toUnits K`. This is the same construction
  that defines `R.expChartedSpace` from the image of `G`, applied to the closed subgroup `K`.
  A definition, not an instance.
- `cartanMap : R.maximalCompact × R.pSpace → G`, `(k, X) ↦ k * R.exp X`, with `cartanMap_apply`.

The module does not prove that `R.compactLieAlgebra` equals the `+1`-eigenspace
`R.realKAlgebra = {X ∈ R.lieAlgebra | X† = -X}` (as subspaces of `𝔸`). Mathematically they
are equal: `X ∈ R.compactLieAlgebra` means that `exp (t X)` lies in the image of `G` and is
`†`-unitary for every real `t`, that is, `X ∈ R.lieAlgebra` and `X† = -X`. So
`R.compactLieAlgebra` is Wallach's `𝔨`, a complement of `𝔭` in `R.lieAlgebra`
(`RealReductiveGroup.isCompl_realKAlgebra_pSpace`).

## Sources and comparison

N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
`wallach-1988-real-reductive-groups-i` (SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`; PDF page = printed page
+ 20).

- 2.1.5, printed p. 44: `K₀ = {g ∈ G₀ | θ(g) = g}`, and the Lemma: the map `K₀ × 𝔭 → G₀`,
  `(k, X) ↦ k exp X`, is a surjective diffeomorphism. This is the statement here, for the
  linear group `G = G₀`, with the factors in the same order.
- Theorem 2.1.8(1), printed p. 46: for a real reductive group `G` (a finite covering of `G₀`)
  with `K` the inverse image of `K₀`, the map `𝔭 × K → G`, `(X, k) ↦ exp X k`, is a
  surjective diffeomorphism. For the linear groups of this module the two orders are
  equivalent: `(exp X k)⁻¹ = k⁻¹ exp (-X)`, and inversion is a homeomorphism and a
  diffeomorphism of `G` and of `K` for their exponential charts (for `G` by
  `RealReductiveGroup.lieGroup`; for `K` because its charts are transported from the Lie group
  `toUnits K`, `IsExpLieAlgebra.lieGroup`).

Differences of scope:

- *Linear groups only.* `RealReductiveGroup` is Wallach's definition with trivial covering, so
  the statement is Lemma 2.1.5 and the linear case of Theorem 2.1.8(1); finite coverings of
  `G₀` are outside it.
- *Algebra with involution instead of matrices.* `(𝔸, †)` replaces `(M_n(ℝ), transpose)`;
  `Langlands/Representation/RealReductive/Basic.md` compares the two settings. Under that
  comparison `R.maximalCompact` is `K₀`, `R.lieAlgebra` is the Lie algebra of `G₀` and
  `R.pSpace` is Wallach's `𝔭 = {X ∈ 𝔤 | X* = X}`.
- *Explicit manifold structures.* Wallach's diffeomorphism refers to the Lie group structures
  of `K₀` and `G₀`. Here they are the exponential charts `R.compactChartedSpace` and
  `R.expChartedSpace`, built from the closed subgroups `toUnits K` and `toUnits G` of `𝔸ˣ`.
  The statement asks for the homeomorphism separately, for the given topologies.

## Why it holds

This module contains no proof. The mathematical argument (Wallach's proof of Lemma 2.1.5,
written for the algebra `𝔸`) is the following. Give `𝔸` the inner product
`⟨x, y⟩ = Tr(L_{x† y})`, positive definite because `†` is positive, for which `†` is the
adjoint of left multiplication; `†`-self-adjoint elements are then diagonalizable with real
eigenvalues.

1. *Polar factors.* For `g ∈ G` let `u = toUnits g`. Then `u† u` is self-adjoint and positive
   definite, so `u† u = exp (2X)` for a unique self-adjoint `X`. Since `u† u` lies in the hull,
   so do its integer powers `exp (2mX)`. Each defining polynomial `p` of the hull gives an
   exponential polynomial `t ↦ p(exp (tX))` vanishing at every even integer, hence identically.
   So `exp (tX)` lies in the hull for every real `t`. The path `t ↦ exp (tX)` from `1` stays
   in the hull, and the image of `G` is open, hence closed, in the hull, so `exp (tX)` lies
   in the image of `G` for every `t`. Hence `X ∈ R.lieAlgebra` with `X† = X`, that is,
   `X ∈ 𝔭`.
2. *The fixed factor.* `k = g exp (-X)` satisfies
   `toUnits k† toUnits k = exp (-X) u† u exp (-X) = 1`, so `k ∈ K`
   (`RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`), and `g = k exp X`:
   the map is surjective.
3. *Injectivity and the inverse.* If `g = k exp X` with `k ∈ K` and `X ∈ 𝔭`, then
   `u† u = exp (2X)`, and `exp` is injective on self-adjoint elements. So `X = ½ log(u† u)`,
   and the inverse `g ↦ (g exp (-X), X)` is continuous because the logarithm is continuous
   (indeed analytic) on positive definite elements.
4. *Smoothness.* In the exponential charts, the map and this inverse are composites of
   multiplication, `exp` and the logarithm of positive definite elements, so they are smooth.

The design note `notes/representation/real-reductive-groups-design.md` (S1.2) describes a
route through the left regular representation, which turns `(𝔸, †)` into a transpose-stable
polynomially defined matrix group, so that the Library's polar-factor results for such matrix
groups (modules `Langlands.Group.InternalPolarFactors` and `Langlands.Group.AlgebraicPolar`)
supply step 1 inside the hull.
