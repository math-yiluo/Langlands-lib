# Regularized pairings of finite linear combinations

Suppose that a regular unitary expansion on each normalized Levi slice evaluates to a finite linear combination of regular unitary expansions on the same slice. `regularizedPairingFiniteLinearity` gives the same combination of the full regularized pairings, using common Haar weights. The coefficients can be chosen anew for each such set of data, so the result applies at fixed outer split and compact variables in a lower-rank calculation.

On a single slice, scale the polynomials of each summand by its coefficient. Index their disjoint union by the pair consisting of the summand index and one of its exponents. This permits repeated exponents. The union has the stated pointwise evaluation, so the presentation independence theorem identifies its regularized integral with that of the original expansion. Scalar multiplication of the regularized cone integral gives the desired coefficient on each summand. The proof interchanges the resulting finite sum with the Haar-weighted sum over standard parabolics.

This gives the finite linearity of the regularized pairing used with compact finiteness in Delorme, p. 29 following (7.23). [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)
