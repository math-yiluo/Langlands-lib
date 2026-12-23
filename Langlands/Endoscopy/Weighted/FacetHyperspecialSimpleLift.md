# Integral simple lifts of a primitive test pinning

Let `C` be an integral Levi datum over a nonarchimedean local field `F`, `K` the separable
closure of `F` and `O` the valuation ring of its spectral valuation. Let `a` be a test
pinning of `C`, so that the pinned vectors of the simple roots of `a.p` are primitive in the
geometric lattice of `C`.

`TestPinning.exists_integral_simpleLift` shows, when `2 ≠ 0` in `K`, that the simple lift
`a.m.simpleLift j` of each simple root `j` is the image in `G(K)` of an integral point of the
base change of the hyperspecial model `C.B` to `O`. The instances on `O` are those of
`FacetHyperspecialSplit`.

## Proof

1. `exists_integralSplitTorus` gives a closed fibrewise maximal split torus of
   `C.B.baseChange O K` whose generic fibre is the torus of `a.p`. The base change is
   reductive (`isReductive_of_reductive_localField`, then `baseChange`).
2. Primitivity of the pinned vector `e_j` in the geometric lattice (`a.primitive j`) is
   transported to primitivity in the Lie lattice of `C.B.baseChange O K` by
   `mem_geometricLattice_iff_split` and `integers_iff`.
3. `PinnedOrbit.kostantRootPoints_mem_integralPoints` shows that `x_j(1)` and `x_{-j}(-1)`
   are integral points.
4. The Weyl point `x_{-j}(-1) x_j(1) x_{-j}(-1)` (`weylPoint_eq_rootPoints`) is then an
   integral point, as a product of integral points. By `InitialExpansion.simpleLift_eq` it is
   the simple lift `a.m.simpleLift j`, read through `constantPoint_eq_sectionsCoeffEquiv`.
