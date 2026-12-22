# Pinned split GL coordinates for the principal comparison

This internal construction realizes the matrix automorphism of
`Shimura.KottwitzDual.twist` on the split general linear group scheme. It
covers the twist with trivial action on coefficients, as in `glTwist_one`.

`PrincipalCuts.SplitGL.anti` is the rational point corresponding to the
signed antidiagonal unit. `pinned` is the composite of the contragredient
scheme automorphism and conjugation by this point. In `matrix_pinned`,
composition of scheme morphisms gives successive application on points.
The constant point over the base is the point itself, so the inner
automorphism becomes matrix conjugation. For the contragredient, apply
`pointsEquiv_contragredientIso` and commute inverse transpose with the map
from global sections to the base ring. This gives precisely the signed
inverse transpose. Injectivity of the point equivalence and the matrix
identity `twist_twist` give involutivity on rational points.

`matrix` uses `GeneralLinear.rationalPointsMatrixHomeomorph` to identify the
rational topology with the matrix topology. The same formula therefore
supplies the twist equation of `PacketTable.GLComparison.splitCoordinates`.
For a cut complex with this split twist the two GL charts require just the
volume calibrations on one common compact set with nonempty interior.
`GLComparison.Split.involutive` supplies the involutivity of the operator's
matrix twist. No coefficient automorphism or unitary restriction of scalars
is included here.
