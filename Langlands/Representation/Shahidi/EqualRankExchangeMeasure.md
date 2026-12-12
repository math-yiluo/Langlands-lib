# Inversion of the equal-rank integration coordinate

`equalRankExchangeHaar` is the weighted restriction of the given additive matrix Haar measure to the invertible matrices. The weight is the inverse of `equalRankDeterminantDensity`, which is the normalized absolute determinant to the power of the matrix size.

The determinant density recovers the additive measure on the invertible locus. For a function vanishing on singular matrices the integral over that locus gives the full additive integral. The resulting multiplicative measure is a positive multiple of the canonical Haar measure and hence invariant under inversion. `equalRank_integral_invertedCoordinate` transfers both integrability and the integral through the density and inversion, with the density evaluated at the inverse matrix.
