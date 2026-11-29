# Truncation and Fourier integrands for finite packets

`WavePacketTruncatedIntegrandsStatement` concerns a finite packet on a
standard parabolic. The coefficients are continuous and vanish off a
compact spectral set. On that set the individual families are jointly
continuous in frequency and group variable and invariant under the
left rational subgroup. They transform under the split central point
with the imaginary parameter power. The central point has logarithm
given in a basis of the real central directions, and the spectral
chart records the corresponding dual frequencies.

`wavePacketTruncatedIntegrands` proves continuity of the full quotient
packet and expresses its truncation as the spectral integral of the
truncated weighted family. Each weighted family is continuous on the
closed spectral set and vanishes on the closure of its complement
because its coefficient is continuous. Pasting on those two closed
sets gives joint continuity. The normalized spectral measure is a
finite scalar multiple of coordinate Lebesgue measure and is locally
finite, so the compact-support truncation integral applies.

At a quotient point represented by a norm-one point times the given
central point, the truncated integrand is the positive Fourier phase
times the weighted sum of the individual norm-one truncations. The
proof first factors the phase of the entire weighted family. Finite-sum
linearity and the full-to-norm-one restriction identity then express
the remaining factor in terms of the individual norm-one truncations.
These identities give the inputs to the equal-frequency pairing.

The proof implements the use of Arthur truncation and the split-centre
Fourier transform in E. Lapid, *On Arthur's asymptotic inner product
formula of truncated Eisenstein series*, Clay Math. Proc. 13 (2011),
§8, p. 328 (volume PDF p. 337).
