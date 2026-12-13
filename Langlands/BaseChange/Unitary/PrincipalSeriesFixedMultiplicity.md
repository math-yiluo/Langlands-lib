# Multiplicities of Jacquet characters and the fixed Weyl labels

This gives the weight-space argument for the spherical coefficient in Labesse (1990), Proposition 7′. It derives the comparison from ordinary Weyl weights, a permuted grading on the ambient representation and retention of the absolute stabilizer in a cyclic subrepresentation.

`coefficient_eq_card` groups a labelled sum by character and applies linear independence of distinct complex characters. Two comparisons use identities on the whole torus.

* `NormComparison.jacquetTwistCoefficient_eq_fixedWeightMultiplicity` compares the generalized weight expansion of `PrincipalSeriesJacquetWeights` with the fixed-label trace of `PrincipalSeriesPermutedTrace`. The descended operators agree on coinvariant generators. The half-modulus cancels, and norm invariance makes the character of each fixed Weyl label fixed. A fixed character can have no fixed label, in which case its coefficient is zero.
* `finrank_jacquetWeightSpace_eq_card` uses the identity operator and the ordinary labelled trace. The trace of the identity on each generalized weight space is its dimension. Adding the queried character to the indexing set allows absent characters as well.

`jacquetWeightMap` restricts the induced Jacquet map to a simultaneous generalized weight space. For an equivariant embedding and a radical that is a limit of compact subgroups, Jacquet exactness gives injectivity. At equal dimension this gives an isomorphism conjugating the two cyclic operators on a fixed weight space, hence equality of traces.

In `NormComparison.jacquetTwistCoefficient_eq_of_absoluteStabilizer`, every label over a character of the inducing absolute value belongs to the absolute stabilizer. Its retention therefore gives equality of both the ordinary counts and the fixed-label counts, transferring the ambient coefficient formula to the subrepresentation.
