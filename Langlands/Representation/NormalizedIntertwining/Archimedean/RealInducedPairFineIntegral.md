# The four character integrals for a real induced-block swap

`realInducedPairCharacterPermutation` exchanges the two consecutive
character pairs in the expansion of two real induction blocks.
`realSingletonCellIntegral` integrates a scalar function on the signed
inversion cell of a permutation of singleton blocks.
When the first crossing gap has positive real part, the other three
crossing gaps also have positive real part. Each prefix integral is
absolutely convergent by the singleton strict-cone presentation.

Length-additive multiplication of the inversion cells and Fubini identify
the integral for the pair permutation with four successive adjacent
integrals. Each of these equals the character Frobenius map times its
lowest-mode scalar. The four maps compose to `RealInducedSwapGeneric.rawMap`,
including the inclusion that forgets the initial two discrete-series
Fourier conditions.

The four-character permutation is the singleton refinement of the exchange
of two size-two blocks. The refinement preserves the Weyl representative
and the product measure on the inversion coordinates. Consequently
`real_inducedPair_integral_eq_rawMap` expresses the integral in the original
two-block coordinates by the same four-crossing formula.
