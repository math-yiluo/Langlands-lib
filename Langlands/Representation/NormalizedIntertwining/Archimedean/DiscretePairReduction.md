# Scalar normalization for two archimedean discrete series

`pair_perm_eq_one_or_swap` shows that a permutation of two indices is the identity or
the swap of the two indices. For the identity permutation the inversion coordinates are
empty and the unnormalized integral is evaluation. `exists_identity_unnormalized`
records this with the constant presentation `identityPresentation` of the module
`IdentityPresentation`, whose denominator is one. The normalized operator of the identity
is regular everywhere by `normalizedHolomorphicAt_one` of the same module.

For a nontrivial inversion the denominator of the pair L-factor has no zero at the
parameter difference or at its translate by one, under the lattice condition of Lemma
I.4 (ii). The exponent of a unitary discrete parameter has zero real part. Over the
real field, two character blocks give a real Gamma factor with an integral parity
shift. A character and an induced block give a complex Gamma factor with a shift by
half the absolute weight. Two induced blocks give complex Gamma factors shifted by
half the absolute values of the difference and the sum of the weights. Over the
complex field the shift is half the absolute weight difference. In each complex Gamma
factor, the shift plus the sum of the two discrete parameters is an integer. The pole
equation would therefore make the real part of the argument minus that parameter sum
an integer. Translating the argument by one preserves the complement of the lattice.
The proofs use `realLFactor_regular_iff` and `complexLFactor_regular_iff` to apply this
calculation to every factor.

`real_discretePair_of_unnormalized` and `complex_discretePair_of_unnormalized` take the
single Weil parameter provided by each discrete block. The Gamma calculation above shows
that the numerator of the normalizing factor is nonzero at the point. They then apply
`normalizedHolomorphicAt_of_unnormalized` of the module `NormalizePresentation`. That
theorem multiplies a presentation of the unnormalized integral by the reciprocal of the
normalizing factor. The result is a normalized presentation that is regular wherever
the unnormalized one is regular and the numerator is nonzero. The remaining hypothesis
of the two specializations is a presentation of the unnormalized integral that is
regular at the point in question.

The integral and normalization conventions come from C. Mœglin and J.-L. Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.1, p. 607, §I.3,
pp. 610–611, and §I.4, Lemma (ii), pp. 611–612.
