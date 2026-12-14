# Splitting the virtual generator and clearing denominators

`virtualReferencePower` proves `VirtualReferencePowerStatement`. Write
\(M=K[g]\) and \(j\) for its restricted involution. Commutativity turns
\(j\) into a ring automorphism. The inclusion into the ambient algebra
identifies \(g j(g)\) with the rational multiplier. Hence
`virtualReferenceValuations` gives the two finite valuation hypotheses
of `virtualWeilAdjustment`, while `virtualReferenceConjugation` supplies
its embedding hypothesis. Applying the adjustment gives the factorization,
the involution identity, integrality, the weight and the local unit property.
Transport of integrality and invariance of `IsWeilNumber` under rational
algebra embeddings give the complex Weil numbers.

For an element \(y\) of value one at every prime above \(p\), `clear_away`
first obtains an integral multiple from algebraicity over the integers and
takes the absolute value of the multiplier. It removes the entire \(p\)-part
of this positive integer. At primes away from \(p\) the removed power has
value one. Above \(p\) the remaining integer has value at most one and
\(y\) has value one. The valuation criterion for the ring of integers
therefore proves integrality of the new multiple. Taking the product of
the denominators so obtained for \(t\) and \(t^{-1}\) gives a common
denominator still coprime to \(p\).
