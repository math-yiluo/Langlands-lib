# Normalized rank-one integrals in a singleton unitary product

For a singleton product of size-two unitary matrices, evaluation
identifies the centralizer of a product group point with the stabilizer
of a vector in the rank-one coordinates if their matrices have the same
commutant. The proof checks commutation by evaluating at the unique
index and uses the intertwining identity for `rankOneSignatureMatrix`.
The Lie submodules are identified by evaluation on skew-adjoint
commutants. In particular, evaluation transports the full ambient
trace density to `rankOneUnitaryExp` at the given scale.

The integral comparison assumes ambient Haar measure of trace scale one
and compatible orbit measures of the same trace scale at the product
group point. It also assumes a rank-one vector \((x,\rho)\) with real
\(\rho>0\), nonzero quadratic form and closed orbit, whose matrix has the
specified commutant. The test is continuous and its pullback by inverse
conjugation on the factor group has compact support.

The centralizer equivalence induces a homeomorphism of the spaces of
left cosets. Pushing forward the group, subgroup and quotient measures
preserves the Weil formula. The trace-density comparison then gives
the hypotheses of `harrisShelstadRankOneQuotientNormalization`. The
pullback test is constant on each left coset, so its subgroup average
is the test on the quotient multiplied by the centralizer mass. The
Weil formula and `integral_rankOneOrbitMap_eq_normalized` give the
integral over the factor group as this mass times the normalized
rank-one fiber integral.
