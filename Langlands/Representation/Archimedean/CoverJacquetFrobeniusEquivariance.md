# Equivariance of the covered Frobenius section

The map `CoverJacquetEigenquotient.frobeniusCompactFinite` takes the compact
restriction of the Frobenius section into the compact-finite part of the common
compact picture. The compact orbit of the restriction consists of restrictions
of translates of the original vector. In particular this map intertwines the
lifted maximal compact actions.

The proof of `hasDerivAt_frobeniusSection` computes the derivative of
translation by the inverse of a lifted exponential. The lifted Iwasawa
coordinates and the continuous extension of the Jacquet projection on each
compact orbit span give manifold smoothness of the section. Its derivative
at the identity is linear in the Lie algebra direction. In compact directions
the derivative stays within the Hilbert orbit span, as seen by differentiating
after orthogonal projection. The split derivative is the split character of
the Jacquet quotient, and the nilradical derivative vanishes. An adapted
basis gives the identity for every direction. Compact adjoint covariance and
right parabolic covariance then give the derivative at every group element.

This proves the equivariance calculation used in the Jacquet-module
construction for the subrepresentation theorem in the lifted setting.
[Wallach, *Real Reductive Groups I*, §3.8](https://doi.org/10.1016/C2013-0-10714-2)
