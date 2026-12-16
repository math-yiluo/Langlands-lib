# A rational orbit meeting several regular elliptic conditions

`kpRegularRationalOrbit` proves `KPRegularRationalOrbitStatement`. Fix a number
field $K$, a positive rank $n$, and a finite set $S$ of finite places. At each
$v\in S$ suppose a predicate $P_v$ holds at all regular elliptic elements of
$\mathrm{GL}_n(K_v)$ sufficiently close to the identity. There is a single
rational determinant-one matrix whose image at each such place is regular
elliptic and satisfies $P_v$. At every other finite place the matrix and its
inverse are integral. This form allows the predicates to express nonvanishing
of orbital integrals. It does not require the predicates themselves to be open.

This internal result combines local power maps and strong approximation.
For a characteristic-zero nonarchimedean local field, the continuous map
$$
x \longmapsto \det(x)^{-1} I_n\cdot x^n
$$
fixes the identity and takes values of determinant one. The $n$th powers of
the inverse image of any identity neighbourhood still form an identity
neighbourhood by `localFieldPowerMapOpenAtOne_generalLinear`. Thus
`BaseChange.normNeighbourhood` gives a regular elliptic $x^n$ in those
powers. Scalar multiplication preserves regular ellipticity, proving
`kpRegularElliptic_det_one`.

At each prescribed place take the interior of the set on which regular
ellipticity implies $P_v$. Intersect that neighbourhood with the open
regular elliptic locus. The preceding lemma supplies a determinant-one
point in this intersection, so `kpRationalApproximation` applies.
