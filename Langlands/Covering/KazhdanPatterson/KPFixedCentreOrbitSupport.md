# Compact sets of representatives for supported adelic orbital integrands

For the adelic group of determinant norm one in positive rank, `kpAdelicOrbitTail_of_isCompact` gives a useful choice of the compact set in `hasKPOrbitProjection_adelic`. Assume the group is Hausdorff and locally compact. Let $C$ be compact in the quotient by the centralizer of an element $\delta$. There is a finite set $S_0$ of places such that for every finite $S\supseteq S_0$ there is a compact set $B$ of adelic matrices satisfying

* every member of $B$ is the identity on $S$ and integral with integral inverse elsewhere,
* $C$ lies in `kpAdelicOrbitTail S hr δ B`.

This allows the same restriction for two integrands when the union of their supports lies in a compact set. The compactness of the supports is a separate hypothesis in this application.

The proof uses `leftQuotient_exists_isCompact_image` to choose compact representatives for $C$. By `kpOrbit_uniform_integral`, a compact family of adelic matrices is uniformly integral outside a finite set. Indeed, in the restricted product the boxes allowing arbitrary entries at finitely many places and imposing the integral subgroup elsewhere form an open cover. A finite subcover gives the assertion by taking the union of the exceptional sets.

`kpOrbitErase` replaces the selected coordinates by identities by multiplying on the left by the inverse of `kpOrbitInsert` applied to the selected coordinates. The image of the compact representatives under this continuous operation is the desired $B$. Reinserting the coordinates recovers the original representative. Normalization fixes this matrix because it already has determinant norm one.
