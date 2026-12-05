# Rational coefficients of spherical Satake base change

For a spherical base change datum `B` and a rational spherical Hecke function `f`, `SphericalBaseChange.mapDomain_baseExponent_of_satake_eq` identifies the coefficients of `B.hom f` grouped by base Iwasawa exponent with those of `f` grouped by the norm of the extension exponent.

The lemma `grouped_coefficients_apply` evaluates a weighted rational coefficient sum at one exponent. In the complex Satake identity both sides carry the same nonzero power of the square root of the residue characteristic by `twoRhoPairing_normCochar`. Cancelling that factor gives the rational identity. The lemma `sum_weighted_mapDomain` then allows the coefficients to be weighted in any field of characteristic zero.
