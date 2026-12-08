# Parabolic and compact derivatives in the induced pairing

For a compact-finite induced vector, `slice_rightDerivative_parabolic` applies the slice formula from `CompactChartDerivative` in a block upper triangular direction. Apart from the inducing character, the derivative is the sum of the right derivatives in the diagonal blocks, computed on the compact-finite block functions.

`leviPairing_rightDerivative_parabolic` substitutes that identity on each side of the sesquilinear pairing. The sum of the block contributions is zero by `leviPairing_skew_coordApply`. The remaining scalar is the conjugate of the first character derivative plus the second character derivative.

For a skew-Hermitian tangent, the exponential curve stays in the maximal compact. The slices on this curve have finite expansions with fixed Levi functions. Pointwise differentiation gives the expansions of the derivative slices. The product rule on the two finite expansions proves `hasDerivAt_leviPairing_compact`.
