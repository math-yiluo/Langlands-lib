# Toral coordinates and root-line splitting of the geometric lattice in a test chart

Let `C` be a local Levi datum over the nonarchimedean local field `F`, with separable closure
`K` and normalized additive valuation `ν` on `K`. Let `a : TestPinning C` be a test pinning and
`e` an expansion of its pinning data along a word `w`. Its chart `e.chart` expands a pair
`(X, z)` of a toral point `X : ToralPoint D K` (a value `X χ ∈ K` for each character `χ` of the
based datum `D`) and root coordinates `z` into the Lie algebra of `G_K`, where `G` is the group
of `C`.

## Statements

- `TestPinning.toral_nonneg_of_mem`: if the expansion `e.chart.expand (X, 0)` of a toral point
  lies in the geometric lattice `C.geometricLattice`, then `0 ≤ ν (X χ)` for every character `χ`.
- `projection_add_sum`: in an internal direct sum `M = ⨁_w N w` of submodules, let `v₀ ∈ N i₀`,
  let `χ : J → W` be injective with `χ a ≠ i₀` for all `a`, and let `c a ∈ N (χ a)`. Then the
  projection of `v₀ + ∑_{a ∈ s} c a` onto `N i₀` is `v₀`, and its projection onto `N (χ b)` is
  `c b` for every `b ∈ s`.
- `TestPinning.split_mem` (root-line splitting): let `O` be a domain with fraction field `K`
  whose image in `K` is the set of elements of nonnegative valuation, with compatible
  `𝒪_F`-algebra structures, and let `i` be a split torus over `O`, indexed by a finite type `I`,
  of the base change `C.B ⊗ O` of the integral model, whose generic fibre is
  `φ ≫ j` for an isomorphism `φ` of the coordinate split torus with the split maximal torus of
  `a.p` and the inclusion `j` of that torus. If `x` lies in `C.geometricLattice` and has chart
  coordinates `(X, z) = e.chart.expand⁻¹ x`, then `e.chart.expand (X, 0)` and every
  `z b • e.chart.root b` lie in `C.geometricLattice`.
- `TestPinning.mem_iff_of_parts`: suppose (T) `e.chart.expand (X, 0)` lies in the geometric
  lattice exactly when `0 ≤ ν (X χ)` for all `χ`, (R) `z • e.chart.root b` lies in it exactly
  when `0 ≤ ν z`, and (S) the conclusion of `TestPinning.split_mem` holds for every `x` in the
  lattice. Then `x` lies in the geometric lattice if and only if its chart coordinates
  `(X, z) = e.chart.expand⁻¹ x` satisfy `0 ≤ ν (X χ)` for all `χ` and `0 ≤ ν (z b)` for all
  `b`.

## Proof of `TestPinning.toral_nonneg_of_mem`

By the field `toral` of the chart, `e.chart.expand (X, 0) = Ad(g) (dj ξ)` for a tangent vector
`ξ` of the split maximal torus of the pinning `a.p`, its inclusion `j` into `G_K` and the
chart's element `g`, where `ξ` is a toral tangent vector for the coordinates of `X`. The torus
inclusion is a closed embedding (part of `isMaximalTorus` of the split pinning), so
`ToralIntegral.geometric_toral_integral` (module
`Langlands.Endoscopy.Weighted.GeometricToralIntegral`), applied to the integral model `C.B`,
shows that the differential of every character of the torus at `ξ` has nonnegative valuation.
For the character `e.chart.L.weight χ` this differential is the coordinate of `X` at the
corresponding toral linear form, which is `X χ` (`LeviCoordinates.coordinates_apply`).

## Proof of `projection_add_sum`

The projection onto a summand is linear, is the identity on that summand and vanishes on every
other summand (`InternalSum.projection_of_mem`, `InternalSum.projection_of_mem_ne`). Since `χ`
is injective and avoids `i₀`, the summand `N (χ b)` differs from `N i₀` and from `N (χ a)` for
`a ≠ b`.

## Proof of `TestPinning.split_mem`

Write `kbc` for the identification of the Lie algebra of the base change `G_K` with the
geometric Lie kernel of `G` (`Lie.kernelBaseChangeLinearEquiv`). By
`LocalModel.mem_geometricLattice_iff_baseChange` (module
`Langlands.Endoscopy.Weighted.GeometricLatticeBaseChange`), membership in the geometric lattice
is membership in the Lie lattice of `C.B ⊗ O`. By
`IntegralModel.projection_weightSpace_mem_lieLattice` (module
`Langlands.GroupScheme.IntegralModel.SplitTorusWeightProjection`), applied to `i` and the
isomorphism `φ⁻¹`, the projection onto every weight space of the torus inclusion `j` preserves
that Lie lattice. Hence for every character `χ` of the torus, `kbc` of the `χ`-component of
`kbc⁻¹ x` lies in the geometric lattice.

The chart of a test pinning has conjugating element `g = 1`, so its adjoint action is the
identity. By the fields `toral` and `roots` of the chart,
`kbc⁻¹ x = dj ξ + ∑_b z b • raw b`, where `ξ` is a tangent vector of the torus and
`raw b` lies in the weight space of `j` for the character `L.weight (root b)`. The vector
`dj ξ` lies in the weight space of the trivial character
(`Lie.targetMap_mem_weightSpace_zero`). The characters `L.weight (root b)` are nonzero, since
roots are nonzero and `L.weight` is a linear equivalence, and pairwise distinct, since the root map
`D.datum.root` of the based datum is injective. By `projection_add_sum` the trivial component of
`kbc⁻¹ x` is `dj ξ`, whose image under `kbc` is `e.chart.expand (X, 0)`, and its
`L.weight (root b)`-component is `z b • raw b`, whose image under `kbc` is
`z b • e.chart.root b`.

## Proof of `TestPinning.mem_iff_of_parts`

If `x` lies in the lattice, (S) puts `e.chart.expand (X, 0)` and each `z b • e.chart.root b` in
the lattice, and (T) and (R) give the integrality of the coordinates. Conversely, by linearity
of `e.chart.expand` and the field `roots` of the chart,
`x = e.chart.expand (X, 0) + ∑_b z b • e.chart.root b`. If the coordinates are integral, each
summand lies in the lattice by (T) and (R), and the geometric lattice is closed under zero and
addition (`LocalModel.zero_mem_geometricLattice`, `LocalModel.add_mem_geometricLattice`).
