# Exponential germs for a connected discrete series

`HasCartanExponentialGerms Φ ξ` asks that at every regular element fixing a
theta-stable Cartan pointwise under the adjoint action, the restriction of Φ
to its exponential chart is locally a linear combination of exponentials.
The complexifications of the real-linear exponents must represent the central
character ξ. The function Φ already includes any desired normalization.
`HasCartanExponentialGerms.pullback` pulls the result along a continuous
real-linear map using `HasExponentialGerm.comp`.

`hasCartanExponentialGerms_of_discreteSeries` applies this condition to the
absolute Weyl normalization of a regular character function satisfying the
discrete-series formula. It assumes a connected group with full zero group,
a discrete series of the indicated parameter, and the same Haar measure for
the representation and formula. The central character uses the positive
roots selected by the regular parameter.

Fullness of the zero group gives unitarity on the group. The compact formula
then gives `hasRegularOrbitNumerators_of_discreteSeriesFormula`. For each
Cartan, `exists_cartanWeightTransport_with_coroots` applied with the trivial
Lie algebra representation transports the parameter and its character.
Regularity and imaginary values of the Harish-Chandra parameter give an
injective Weyl orbit by `IsCompactCorootTransport.injective`. This supplies
the orbit needed for the numerator formula. Finally,
`hasExponentialGerm_iff_numerator` converts the formula to the absolute
normalization.
