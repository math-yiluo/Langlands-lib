# Reflection of the Levi local coefficient

This establishes the local-coefficient transport underlying the reversal in Shahidi's comparison. Each representation is pulled back along the long Weyl conjugate of inverse transpose. The two representations are interchanged and the additive character is scaled by $-1$.

`reflectParabolic` takes the standard parabolic in the reversed order to the original one. Its lower-left block vanishes by parabolicity of the inverse. The two diagonal projections give `reflectedLevi`. Inverse transpose negates each determinant exponent, so exchanging the blocks restores the covariance scalar at the original spectral parameter.

`reflectPairFunction_mem_shahidiSourceFunctions` combines this scalar calculation with equivariance of the tensor flip and the inverse image of an open right stabilizer. Applying the construction twice gives the equivalence of section membership. Reflection carries the standard Whittaker character to its inverse, allowing the same linear forms on the pulled-back representations.

`leviShahidiLocalCoefficient_of_reflection` now applies the reflected rational coefficient equation to every admissible pair of forms. The nonzero forms required for existence are obtained by reflecting back. The coefficient uses the original scalar measures for intertwining and Jacquet integration, with the rectangular products in the appropriate orders.
