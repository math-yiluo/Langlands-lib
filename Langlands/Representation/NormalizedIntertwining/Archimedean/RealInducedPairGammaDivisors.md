# Reciprocal Gamma products for the four-character expansion

`realInducedPairReciprocalGamma` multiplies the reciprocal real Gamma factors of the four adjacent singleton crossings. A common shift of one gives the factors at the shifted arguments in the numerator of the four scalar quotients.

At the shifted arguments, a valid choice of multiplier denominator removal records exactly one Gamma zero in each chosen crossing, by the explicit pole set of `gammaReal`. Simplicity of the zeros gives the factorization by the power equal to `totalOrder`.

For the unshifted arguments and positive absolute induction weights, a nonnegative real relative exponent makes the final argument have positive real part. A pole in the first factor imposes the opposite parity to that required by either middle factor. If both middle factors have poles, their arguments have nonpositive real parts, and their sum is twice the relative exponent plus a nonnegative parity term. Both are then zero, which forces equal absolute weights and equal exponents. Factoring each simple zero gives `realInducedPair_unshiftedGamma_factor` with the exponent `realInducedPairCharacterPoleOrder`.
