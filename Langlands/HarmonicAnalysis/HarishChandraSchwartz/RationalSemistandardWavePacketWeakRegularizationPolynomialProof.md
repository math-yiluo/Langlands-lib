# Integrability of the regularized weak term

`commonLeviRegularizedWeakIntegrability` proves
`CommonLeviRegularizedWeakIntegrabilityStatement`. Its product measure is the
radical Haar measure times the given unitary orbit measure. The section and
the Levi point in the integrand are arbitrary, and the damping exponent is
any positive real number.

The polynomial spherical estimate bounds the weak terms of the finitely
many compact translates of the section. Taking a common degree and
multiplying by the uniform bound for the orbit density gives one bound for
the whole family of compact translates. With the opposite Iwasawa
coordinates, this bounds the integrand by the square root of the modulus
times the polynomial spherical weight at the translated Levi coordinate,
with the positive regularizing power of the modulus still present.

The modulus-height comparison bounds the logarithm of the modulus above
by an affine function with negative slope in the Levi height. The matrix
height of the fixed left translate differs by at most a constant by
subadditivity. The regularizing power therefore absorbs both the
polynomial loss and the inverse-polynomial weight needed for
`oppositeIwasawaLeviWeightIntegrability`. The resulting majorant is
integrable in the radical variable and independent of the orbit variable.

`aestronglyMeasurable_weakTerm` uses the open right stabilizer of the
section and `oppositeWeakConstantTermIntegrability` for the orbit slices.
The regularizing factor is locally constant in the radical variable. The
majorant and product measurability prove absolute convergence as in
Waldspurger VI.4.1(ii), equation (7).
[Waldspurger, printed pp. 256–257, 261–263 and 309–310](https://doi.org/10.1017/S1474748003000082).
