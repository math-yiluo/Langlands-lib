# Convergent mixed-size real integrals

`realSingletonCellIntegral_gammaRegularized` rewrites a convergent singleton integral at a generic parameter using the entire Gamma-regularized Frobenius symbol. The unit-shifted reciprocal Gamma factor is absorbed into the map. The remaining scalar is the Haar and parity factor divided by the unshifted reciprocal Gamma factor.

Each mixed-size block permutation refines to a length-additive product of two adjacent singleton swaps in the corresponding order. There is convergence on the right region where both character differences have positive real part. Fubini gives the iterated adjacent integrals. The compact Frobenius comparison identifies each expanded composition with the maps on the actual induction window. The change of inversion coordinates gives `RealMixedPair.integral_eq_entireMap` for the two-block integral.
