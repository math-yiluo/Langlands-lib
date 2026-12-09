# Real tests on a small presentation

The real point isomorphism restricts to `centerEquiv` on the full centres.
`smallCharacter` pulls the central character back along that equivalence.
The scalar central points correspond, and pullback commutes with inversion
of the character.

`smallTest` composes the test with the real point map. Smoothness follows by
using the original linear coordinates transported along the real tensor algebra
isomorphism. Compact support on the full norm-one slice is preserved by the
homeomorphism. The multiplicativity of the point map and its agreement on
scalar points preserve positive scalar covariance. The same argument with
the centre equivalence preserves full central covariance.

`smallMeasure` transports the given Borel measure on that slice by the inverse
homeomorphism. It is Haar when the original measure is Haar. The measure
preserving identity transports integrals with the chosen normalization.
