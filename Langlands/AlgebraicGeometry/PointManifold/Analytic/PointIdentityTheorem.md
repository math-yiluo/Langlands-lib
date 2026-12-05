# Identity theorem for analytic maps into complex points of smooth schemes

Let `T` be a scheme over `Spec ℂ`. For a complex point `p` write `pt p` for the image
`p.left (closedPoint ℂ)` of the unique point of `Spec ℂ`. `localValue T U a p` is the
value at `p` of a section `a` over an open `U`, as in
`Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent`.

## Statements

- `localValue_eq_zero_of_notMem_basicOpen` and `mem_basicOpen_iff_localValue_ne_zero`:
  `pt p` lies in the basic open `D(a)` of a section `a` exactly when `a` does not vanish
  at `p`. One direction is `localValue_ne_zero`. For the other, if `pt p ∈ U \ D(a)`
  then the germ of `a` is not a unit. The stalk evaluation `Picard.pointEval` is a local
  ring homomorphism to `ℂ`, so it sends this germ to a non-unit, which is `0`.
- `isOpen_setOf_closedPoint_mem`: for `T` smooth and `s` continuous from a topological
  space to the complex points with `rationalSchemeTopology`, the set of `x` with
  `pt (s x) ∈ W` is open for every Zariski open `W`. This follows from
  `eventually_mem_open`.
- `analyticAt_comp_extChartAt_symm`: a map from a complex analytic manifold `M` modelled
  on `ℂ^n` to a complex normed space that is analytic (`ContMDiffAt` of order `ω`) at a
  point of a chart domain is analytic in the coordinates of that chart. Here
  `contMDiffOn_extChartAt_symm` and `contMDiffAt_iff_contDiffAt` are combined with
  `ContDiffAt.analyticAt`.
- `closedPoint_mem_of_isPreconnected`: let `T` be smooth of relative dimension `N` with
  the analytic atlas `smoothSchemePointCharts`. Let `s : M → T(ℂ)` be analytic, `U ⊆ M`
  preconnected, `O ⊆ U` open and nonempty, and `Z ⊆ T` Zariski closed. If
  `pt (s x) ∈ Z` for all `x ∈ O`, then `pt (s x) ∈ Z` for all `x ∈ U`.

## Proof of the identity theorem

Let `G` be the set of `x ∈ M` such that `pt (s x') ∈ Z` for all `x'` near `x`. It is
open and contains `O`. Since `U` is preconnected, it suffices to show that `G` is closed
(`IsPreconnected.subset_of_closure_inter_subset`).

Let `x` be in the closure of `G`. Choose an affine open `W` containing `pt (s x)` and a
ball `B` around the chart image of `x` whose points correspond, under the inverse chart,
to points sent into `W`. Some point `x₁` of `G` lies in the chart domain with chart image
in `B`. Suppose a point `z ∈ B` had `pt (s (chart⁻¹ z)) ∉ Z`. Since `W` is affine, some
basic open `D(a) ⊆ W \ Z` with `a ∈ Γ(T, W)` contains that point
(`IsAffineOpen.exists_basicOpen_le`). The function `w ↦ localValue T W a (s (chart⁻¹ w))`
is analytic on `B` by `contMDiffAt_of_pointEval`. It vanishes near the chart image of
`x₁`, because points near `x₁` are sent into `Z`, hence outside `D(a)`. Since `B` is
connected, the identity theorem
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) makes it vanish at
`z`, which contradicts the choice of `a`. Hence the whole chart preimage of `B`, a
neighbourhood of `x`, is sent into `Z`, and `x ∈ G`.
