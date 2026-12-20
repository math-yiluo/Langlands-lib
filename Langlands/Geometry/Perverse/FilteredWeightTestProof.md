# Vanishing of morphisms and the factors of a weight filtration

`filteredWeightTest` proves the two characterizations of
`FilteredWeightTestStatement`. The necessary vanishing in each case
follows from `perverseOrthogonality` applied at degree $n$. For the
converses, the argument below works in any category with a t-structure
and two families of bounds satisfying monotonicity and extension
closure. In the arithmetic category these properties follow from
monotonicity for Weil weights, also applied to the dual, and
`arithmeticExtensions`.

First, `upper_of_factors` proves that a common upper bound on the
weights of the factors up to a given stage holds on that stage. It
starts with the zero object and uses extension closure on the
successive triangles.

For the upper test consider the last factor $Q_i$ of $F_{i+1}$.
If $a_i\le w$, all earlier factors also have weights at most $w$.
Otherwise the projection $F_{i+1}\to Q_i$ vanishes by the test.
Exactness then factors the identity on $Q_i$ through $F_i[1]$.
Orthogonality in the t-structure makes this factorization zero, so
$F_i\to F_{i+1}$ is invertible. Transport the vanishing back across
this isomorphism and apply induction.

For the lower test, if $a_i<w$ then $F_{i+1}$ itself has weights at
most $a_i$. Its identity therefore vanishes by the test, so $F_{i+1}$
is zero and satisfies every bound. If $w\le a_i$,
the factor already satisfies the required bound. To apply induction
to $F_i$, take any of the test objects $M$. Every map $M\to F_i$
becomes zero in $F_{i+1}$, so factors through $Q_i[-1]$ by exactness
of the inversely rotated triangle. Such maps vanish by orthogonality
since $M$ lies in degrees at most $n$ and $Q_i[-1]$ in degrees at
least $n+1$. This gives the test at the preceding stage. Extension
closure completes the induction.
