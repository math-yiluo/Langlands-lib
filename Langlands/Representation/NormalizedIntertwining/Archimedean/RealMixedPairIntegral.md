# Convergent mixed-size real integrals

`realSingletonCellIntegral_gammaRegularized` rewrites the singleton integral using the entire Gamma-regularized Frobenius symbol when the adjacent exponent difference has positive real part and is generic for the pair parity. The unit-shifted reciprocal Gamma factor is absorbed into the map. The remaining scalar is the Haar and parity factor divided by the unshifted reciprocal Gamma factor.

Each mixed-size block permutation refines to a length-additive product of two adjacent singleton swaps in the corresponding order. The integral converges when both fine exponent differences have positive real part. The comparison `RealMixedPair.integral_eq_entireMap` also assumes that the ordered block exponent difference has nonzero imaginary part. The two fine exponent differences are real shifts of the block difference, so they share its nonzero imaginary part and are generic for their respective parities.

Fubini gives the iterated adjacent integrals. The compact Frobenius comparison identifies each expanded composition with the maps on the induction window. The change of inversion coordinates recovers the two-block integral, with the phase divided by the product of the unshifted reciprocal Gamma factors.
