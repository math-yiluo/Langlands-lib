# Uniform rank bounds for powers of cubic endomorphism graph bundles

Let \(A\) be a polarized abelian variety of dimension \(g\) with polarization
\(\lambda\) of degree \(d^2\), and let \(\rho\) be an actual action of a
finite integer algebra. For order elements \(b,b^\star\) satisfying the Rosati
identity for \(\lambda\), `Datum.cubicGraphPowerBundle_finrank_sq_le` bounds the
square of the rank of the global sections of the \(k\)-th power of the cubic
graph bundle of \(\rho(b)\), for every \(k>0\). The bound is
\[
  M(1+b^\star b)^{2g}(6k)^{2g}d^2 ,
\]
where \(M\) is `integralOrderIsogenyMultiplier`. The field is algebraically
closed and may have any characteristic.

`Datum.cubicGraphPowerBundle` forms the graph bundle from the existing
`Datum.cubicPowerBundle`. The comparison `Datum.cubicGraphPowerBundleIso`
identifies it with the tensor power of the graph bundle of the cubic bundle.
By `Datum.cubicPowerBundleMumford` and `graphMumfordHom_mumfordPresentation`,
the graph bundle's Mumford map is the sum of \((6k)\lambda\) and its conjugate
by the endomorphism and its dual. The Rosati identity writes the sum as
\((6k)\lambda\circ\rho(1+b^\star b)\).

The graph bundle is ample, so its Mumford map is an isogeny. Finiteness of this
composite implies finiteness of the first factor, whose kernel is finite by
base change. `fieldFiniteKernelIsogeny` makes the first factor an isogeny.
The degree of the first factor is bounded by the multiplier and the degree
of the second is \((6k)^{2g}d^2\) by `Datum.multiplePolarization_degree`.
Multiplying the two degrees bounds the degree of the graph Mumford map.
Ample line bundle vanishing and the Euler-square formula give the asserted
bound on global sections.
