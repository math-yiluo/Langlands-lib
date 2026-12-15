# Irreducible subrepresentations of the outer inductions

For each choice of `CuspidalInductionSummands` and each index,
`unique_subrepresentation` gives existence and uniqueness of an irreducible
subrepresentation of the corresponding outer induction, as a Hilbert subspace.
The ambient group is assumed of inner type.

The coefficient `outerCoefficient` is the restriction of the intermediate
summand to the zero Levi. Its irreducibility follows by writing each Levi
element as its zero Levi part times a split exponential. The latter acts
trivially. Its temperedness follows by transporting the Haar measure on the
zero group and identifying the compact-finite vectors as in
`CartanFullLeviDiscreteSeries`. This time the coefficient estimate is used for
every real power greater than two.

The negative chamber condition on the outer exponent gives Langlands data at
the Hermitian dual exponent, the negative of its complex conjugate. Passing to
the opposite pair and taking the Hermitian dual again gives Langlands data at
the original exponent on that opposite pair.

`ParabolicPair.unique_subrepresentation_of_dual_data` uses the largest proper
submodule assertion of `langlandsQuotientUniqueFromInputs` for the canonical
Harish-Chandra actions on the Hermitian dual side. The opposite intertwining
integral and coefficient limit supply its analytic inputs. Admissibility and
the invariant Hermitian pairing of the two induced representations allow
`hermitianPairingSmallestSubmodule` to give a smallest nonzero submodule on the
original side. `SmallestHilbertSubrepresentation` passes from this submodule
to the uniqueness assertion for Hilbert subspaces.
