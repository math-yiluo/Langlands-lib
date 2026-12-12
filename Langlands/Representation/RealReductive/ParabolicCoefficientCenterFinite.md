# Center-finiteness of covariant Levi coefficients

`parabolicCoefficientCenterFinite` applies to a linear map from a
complex ambient Lie algebra module to smooth functions on the zero
Levi. The ambient module has an infinitesimal character. The coefficient
map satisfies the zero Levi differential identity, the split covariance
with exponent \(\nu+\rho_P\), and nilradical annihilation. Every function
in its image is finite under the zero-Levi enveloping center.

The zero-Levi differential identity makes the kernel stable under the
complexified zero-Levi Lie algebra. The quotient action gives the right
Lie action on the range of the coefficient map. The finite parabolic
center projection and `parabolicCenterTransfer` give scalar action after
split specialization, so `zeroLeviCenterFiniteness` bounds the central
orbit. The range, with its differential action, supplies the witnesses
for `IsEnvelopingCenterFiniteFunction`.

The parabolic differential identities and center-finiteness are used
for the Levi coefficient functions in Langlands, *On the classification
of irreducible representations of real algebraic groups* (1973), §4,
equations (4.6)–(4.8) in the UBC typesetting.
