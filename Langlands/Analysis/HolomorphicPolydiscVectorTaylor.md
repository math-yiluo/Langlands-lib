# Finite-dimensional vector-valued Taylor series on a polydisc

The amplitudes in Casselman and Miličić, *Asymptotic behavior of
matrix coefficients of admissible representations*, Theorem 5.6
(p. 891), take values in a finite-dimensional complex space.
The scalar Cauchy construction in `HolomorphicPolydiscTaylor`
applies to each component in a basis.

The scalar step reindexes the coordinates by `Fintype.equivFin`.
The same reindexing sends the multi-indices and monomial products
to those of the original coordinate type.

For vector-valued functions, apply the scalar result to the
continuous coordinate functionals of a finite basis. Reconstruct
each coefficient by a finite basis sum. The sum of the vector series
is the function, and the triangle inequality bounds the norm of
each term by the finite sum of the norms of its basis components.

For a jointly holomorphic family on an open parameter domain times
a polydisc, the scalar Cauchy coefficients are holomorphic in the
parameters. The same finite basis sum gives holomorphic vector
coefficients and an absolutely summable Taylor expansion at every
point of the product.

`HasSummableMajorantOn` expresses domination of the term norms by a
single summable real family. It is preserved by fixed complex multiples
and finite sums. For `HasNormallyConvergentPolydiscTaylorSeries`, fix
one point of the polydisc and a compact parameter set. Choose a torus
with radii strictly between the coordinate moduli and the disc radii.
Continuity gives a common bound on the product of the parameter set and
the torus. Independence of the Cauchy radii allows the coefficient
estimate on this torus, giving a product of geometric series as majorant.
For vector values sum the coordinate bounds weighted by the norms of the
basis vectors. The estimate is uniform in the parameter for each fixed
polydisc point.
