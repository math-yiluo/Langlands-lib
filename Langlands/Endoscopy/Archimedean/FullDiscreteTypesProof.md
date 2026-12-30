# Passing compact detection through the identity component

`fullDiscreteTypes` starts by showing that the norm-one subgroup is the
whole group. A compact Cartan makes the split central Lie subspace zero,
so the norm-one subgroup contains the identity component $H$. It also
contains $K$, and $K$ meets every component. Thus every discrete series in
question is unitary on $G$.

For a connected group with a compact Cartan, identify the group with its
norm-one subgroup by `fullSliceEquiv`. Transport the compact Cartan, Haar
measure, matrix representation and the discrete series across this
identification. The compact intertwiner is unchanged on vectors. Apply
`discreteTypes` and pull back the resulting finite set of models. This gives
a finite family of irreducible unitary representations covering the detected
connected series up to continuous linear equivalence.

Now take a full discrete series $\pi$ detected by a nonzero $K$-map $T$.
With one fixed Haar measure, `exists_connectedDiscreteSeriesParameter`
provides a discrete series $\sigma$ of $H$ with an intertwining isometry
$j\colon\sigma\to\pi|_H$. The adjoint $B=j^*$ intertwines in the opposite
direction by unitarity. The composite $BT$ intertwines on $K\cap H$ and is
nonzero. Indeed, choose $x$ with $Tx\ne0$. By irreducibility some translate
of the line through $Tx$ has nonzero image under $B$, by
`exists_nonzero_translated_composite`. Write the translating element as
$hk$ with $h\in H$, $k\in K$. If $BT=0$, then
$B\pi(hk)Tx=\sigma(h)BT\tau(k)x=0$, a contradiction.

The connected argument for $H$ now gives a finite list of models $\rho$.
Compose the inverse of a continuous intertwining equivalence
$\sigma\simeq\rho$ with $j$ to get a nonzero bounded map from $\rho$ to
$\pi|_H$. For each $\rho$, apply `finiteExtensions` to the subset of
detected full series admitting such a map. The union of the finite sets
so obtained lies in the detected family and represents every member up to
unitary equivalence.
