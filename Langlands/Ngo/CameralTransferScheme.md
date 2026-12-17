# Scheme realization of split endoscopic transfer

In the split case of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 2.5.1, pp. 37–38, the restriction of equivariant maps defines
a morphism of group schemes once the groups are identified with the root
subgroups. This module works with arbitrary affine representatives $M,N$
over the two characteristic bases. The identifications $e,f$ of their
affine point functors with the respective root functors are inputs.

For $h$ a root subdatum, `transferPullback h M` is the base change of $M$
along the map of characteristic bases. The isomorphism `transferPullbackIso`
identifies its affine points with those of $M$ on tests with the composite
structure map. `transferOnPoints` then applies the chart $e$, restricts
by `transferRoot`, and applies the inverse chart of $f$. The identity
`transferOnPoints_comp` expresses compatibility with the two charts.

`transferScheme` realizes this natural transformation by a group scheme
homomorphism using `AffinePointComparison.map`. The theorem
`isTransfer_transferScheme` proves the formula on points, and
`IsTransfer.unique` uses the affine source to deduce uniqueness from it.
If restriction is an isomorphism of functors over an affine test, the
same is true after composing with the chart isomorphisms. Thus
`AffinePointComparison.isIso_baseChange_map` proves `isIso_transferScheme`.
The regular comparison of `CameralTransferRegularStatement`, through
`transfer_isIso_of_bijective`, would supply that hypothesis over every
affine test above the ambient regular locus.
