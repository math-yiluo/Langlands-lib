# Weak constant term orthogonality for the zero-dimensional matrix representation

`wavePacketWeakConstantTermRankZeroOrthogonality` proves
`WavePacketWeakConstantTermRankZeroOrthogonalityStatement`, the case
\(N=0\) of weak constant term orthogonality for a closed matrix
representation into \(\mathrm{GL}_N\).

Every point of the group over any test scheme is the identity because the
representation is a monomorphism and \(\mathrm{GL}_0\) has one point over
that scheme. Every standard parabolic therefore represents the full
subgroup functor. The standard parabolic order gives `P = fam.top`.
The full weak constant term of the logarithmically square-integrable
form is the form itself, by `isWeakConstantTerm_top` and uniqueness.

Fix a square-integrable inducing form for the full parabolic. The theorem
`isWavePacket_top_ambientProfile_mul` gives a wave packet by multiplying
this form by an ambient Fourier profile. Choose a smooth bump on the
ambient spectral coordinates normalized to integrate to one for
`spectralMeasure`. The adelic group has only its identity point, where
the character logarithm is zero, so the profile equals one. The packet
is the inducing form itself.

The full rational quotient has one point and its Haar measure has finite
nonzero mass. The orthogonality hypothesis then sets the product of the
tested form and the conjugate of the inducing form to zero at identity.
Conjugating gives the value of the Levi integrand, which is identically
zero on every positive slice and hence integrable with zero integral.

This case is a direct application of the full-parabolic packet
construction to the weak constant term pairing. The general pairing
condition appears in (3.7), p. 15, and its relation to packet orthogonality
in the use of Lemma 7.11, p. 35, of Patrick Delorme, *On the spectral
theorem of Langlands*, Advances in Mathematics 426 (2023), 109107.
The PDF in `delorme-2023-spectral-theorem-langlands` has SHA-256
`9b2e82af72ac45c9745357d475153d43d29ec3e1ea68bf51980acf466110e2df`.
