# Proof of the isotypic estimate and summation step

`Langlands.Stabilization.Local.DiscreteMass.discreteMass` proves
[`Langlands.Stabilization.Local.DiscreteMass.Statement`](DiscreteMass.md).
For the fixed irreducibles of the normalized automorphic action it
proves the factorization behind (1) and derives (3) and absolute
convergence from the counting and decay hypotheses (2) and (4) of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.3, pp. 1231–1232
(`moeglin-waldspurger-2016-twisted-stabilization-2`).
The additional induced terms of the trace-discrete spectrum are
outside this calculation.

## A fixed isotypic part

The hypothesis `MultiplicityTwistStatement` says that the operator
on the multiplicity space preserves norms. Its trace is \(z\).
In a finite orthonormal basis Cauchy–Schwarz bounds
each diagonal entry in absolute value by one. Summing gives
\(|z|\le m\). A second unitary extension multiplies this operator
by an inverse circle scalar. Factoring the scalar out of the diagonal
sum proves independence of the modulus.

The integrated action \(X_p\) belongs to the bicommutant. For each vector the
norm of the integrand is the absolute value of the normalized test
`L.B.test f p` times the norm of that vector. This test includes the
height character and the inverse central determinant of X.5.1,
p. 1206, also at frequency zero. The test is integrable and the orbit
map is almost everywhere strongly measurable. Hence a bounded
intertwiner passes through the vector integral and commutes with
the action inside it.

Assume the compression of \(X_p U\) to the isotypic part is trace
class. The hypothesis `FixedIsotypicTraceStatement` applied to \(X_p\)
gives trace class for the single-copy operator and identifies the
isotypic trace with the single-copy trace times \(z\). Commuting the
two complex factors gives `Fixed.value` equal to \(z\) times
`Fixed.character`. Taking absolute values recovers (1).

## A summable and integrable bound

For the summation, comparison with the assumed counting sum first
gives summability of \(|z_i|/(1+r_i)^k\) for the given nonnegative
sizes \(r_i\). Assume trace class as above for every \(i,p\).
Let \(n\) be one more
than the dimension of the real height space. Use the rapid decrease
bound at \(N=k+n\). Since \(1+r_i+\|p\|\) dominates both
\(1+r_i\) and \(1+\|p\|\), the absolute isotypic trace is bounded by
\[
  \frac{C_{k+n}|z_i|}{(1+r_i)^k}\,(1+\|p\|)^{-n}.
\]
The first factor is summable and the second is integrable by
`integrable_one_add_norm`. The factorization transfers the assumed
almost everywhere strong measurability of each single-copy trace to
the isotypic trace. Domination proves integrability for each index
and summability of the absolute values at every frequency. Finally,
integrating the bound for each \(i\) multiplies the first factor by
the same finite integral. Comparison with this summable family proves
summability of the integrals of the absolute values.
