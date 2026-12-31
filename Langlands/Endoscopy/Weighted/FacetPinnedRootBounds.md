# Lie lattice inequalities from pinned root values

`ChevalleyLieCoordinates.bounds_iff_of_rootCoordinates` gives the
coordinate equivalence of `KPSplitChevalleyLatticesStatement` at a
specified translated apartment point. It assumes that the relative
root system is reduced and that conjugation by \(g\) carries the pinned
torus to the apartment torus. The conjugated pinned root parametrizations
must be root coordinates for distinct relative roots at the given point,
with constants \(v(\alpha)\). In the notation of the split statement the
translating element \(h\) is \(g^{-1}\).

The proof specializes `mem_lieFiltrationReal_adjoint_iff_split` of
`KPSplitRootLie`. The tangent condition on the toral term supplies
\(\xi\) whose character differentials in the coordinates of
`LeviCoordinates.weight` are exactly \(X(\chi)\), by `coordinates_apply`.
Surjectivity of `weight` thus identifies the entire toral test. The
root summand for \(j\) is the differential of the pinned root map at
the scalar \(z_j c_j\), with \(c_j\) the prescribed order-zero factor.
The real bound \(s-v(\alpha_j)\) is the real image of `rootDepth v s j`.
The same point and parametrizations work for every rational depth
and all coefficient tuples.
