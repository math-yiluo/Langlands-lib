# Weighted integrability of tempered characters

`RealReductiveGroup.temperedCharacterWeightIntegrable` applies
`RealReductiveGroup.temperedCharacterWeightComparison` to two estimates.
The weighted integral estimate is applied to the ambient group. For each proof
`hI` of inner type, the basic inequality is applied to `R.zeroReductive hI`,
with the Borel structure on its own norm-one group supplied by the reduction.
The representation universe is unchanged.

The reason for the different groups is that the character bound is needed
on the norm-one group, whereas the weight uses the ambient Iwasawa coordinates.
The reduction transports the character, discriminant and length, then absorbs
the polynomial loss in the basic inequality by increasing the
exponent of $1+\sigma$. The resulting majorant is a constant multiple of
the integrable product of the reciprocal Weyl denominator and the
Harish-Chandra weight.

The character estimate follows the form of Wallach, *Real Reductive Groups I*
(1988), Corollary 8.6.3, p. 322. The geometric estimate is motivated by Harish-Chandra,
*Discrete series for semisimple Lie groups II* (1966), Theorem 5, p. 32.
The precise hypotheses of the two inputs are given in
`TemperedCharacterBasicInequalityStatement` and
`WeylDiscriminantWeightIntegrableStatement`.
