# Pairing compact-height cuspidal Eisenstein packets

`IsIwasawaCompact.compactHeightWavePacket` takes the defining
Eisenstein series on a translated contour with the Fourier–Laplace
coefficient of a compact height profile. It uses Lebesgue measure
with imaginary parameters in the \(2\pi\) Fourier convention.

`exists_integral_compactHeightWavePacketGram` gives absolute
integrability of the product of two such packets on the norm-one
rational quotient when the two inducing functions are cuspidal,
automorphic and split-component equivariant and the base parameters
are sufficiently regular. The product integral equals a finite Weyl
sum, indexed once by each Weyl class in `LeviMatchingWeylIndex`, which
carries the simple roots of the source Levi onto those of the target
Levi. The terms use the actual intertwining operator, the conjugated
source coefficient, and the target Fourier–Laplace transform at the
negative conjugate of the Weyl-transformed parameter in relative
coroot coordinates. One positive constant records the normalization
of the target relative split Haar measure.

The proof applies Mellin inversion to the target section and
represents its packet as its rational periodization. The source
series and its packet have a common polynomial height majorant.
Uniform rapid decay of the compact Levi cusp slices and the compact
support of the target profile prove the absolute convergence needed
for unfolding. The same Levi bounds justify testing the radical
and spectral integrals together. For each Weyl term the uniform
growth bound of the defining intertwining integral justifies the
split exchange. Unfolding, the cuspidal Weyl expansion and the
split Fourier–Laplace formula then give the pairing.

This is the initial convergent-contour inner product calculation in
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §II.1, pp. 645–647
(`moeglin-waldspurger-1989-residual-spectrum`). The module performs
the calculation for compact smooth height profiles on the
norm-one quotient with the Library Haar normalization.
