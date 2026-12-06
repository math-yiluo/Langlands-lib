# The inverse coefficient character on the Harris scalar circles

The map `harrisNormOneInverseScalarCharacter` restricts the inverse
coefficient character to the matrix group centre through the norm-one
chart and then pulls it back to the product of scalar circles.

On a circle element supported at one place, the original point has
multiplier one and its matrices are scalar at that place and identity
elsewhere. The one-place highest-weight character formula gives the
exponent as the sum of the contragredient highest-weight coordinates.
The single-place circles generate their finite product, so the entire
restriction is `harrisScalarPowerCharacter` with these exponent sums.

The theorem `harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower`
uses the norm-one matrix centre comparison and the scalar-circle
parametrization of that centre. It identifies the original central-character
test on actual points with the scalar power test on the matrix action.
