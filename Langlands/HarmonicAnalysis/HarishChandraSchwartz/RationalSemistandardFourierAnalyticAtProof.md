# Analytic inputs for semistandard Fourier evaluation

`RationalSemistandard.fourierAnalyticAt` proves
`RationalSemistandard.FourierAnalyticAtStatement`: at the source compact
`K`, with the ambient Haar measure `RationalDynamicSource.ambientHaar K hK`
and the Levi and radical measures `subgroupCompactOpenHaar` of mass one on
their compact traces, every actual semistandard triple carries the input
package `RationalSemistandardFourierAnalyticInputs` for the restricted
closed matrix height and a Levi spherical weight.

## Change of chamber

`exists_standard_presentation` chooses a generic cocharacter `ξ` and a set
of simple roots for which the actual semistandard triple is the standard
one. The private lemma `hasParabolicFactorization_changeChamber` transports
the factorization of the compact along standard parabolics from the
original chamber to `ξ`: it conjugates by representatives of the relative
Weyl group lying in the compact (`mul_mem_iff_of_weylRepresentatives`).
`IsIwasawaPair.rationalChangeMinimal` moves the Iwasawa pair to the new
minimal parabolic, and `standardLeviIwasawaFactorsAt_of_factorization`
projects it to the Levi trace. `rationalXi_changeMinimal` shows that the
ambient spherical function at the same compact does not change with the
minimal parabolic. So the measures and the Xi normalization all stay at
the original compact.

## Estimates

The Levi weight is `rationalLeviXi` at the Levi trace. The Levi height is
the ambient `rationalHeight` restricted to the Levi. The special compact
from `hasSpecialPacketCompact` in the chamber `ξ` is used only as auxiliary
estimate data. It supplies the simultaneous basis and the ambient and Levi
Cartan covers; `SimultaneousStandardBasisAt.leviScheme` and
`finiteCartanCovering_leviScheme` carry them to the Levi scheme. With these
inputs:

- `rationalConstantTermEstimate` gives the constant-term estimate for the
  original radical measure. Its Xi is rewritten by `rationalXi_changeMinimal`.
- `rationalLeviL2Weights_of_upperBound`, applied to `rationalXiUpperBound`,
  gives `L2Weights` for the Levi measure.
- `hasXiBoundedCoefficients_standardLeviCentralSubgroupSquareIntegrable`
  bounds the matrix coefficients of a representation that is square
  integrable modulo the central subgroup `C`, for the given quotient Haar
  measure `μC`. This gives `HasTemperedCoefficients` with height exponent
  zero. The bound applies to `π` and, through
  `unitaryOrbitRepresentative_isDiscreteSeries`, to every unitary orbit
  representative.

## Measures and remaining fields

`radical_isUnimodular` and the modular characters of the ambient group and
the Levi (`ambient_modularCharacter`, `levi_modularCharacter`) give the
right invariance of the three Haar measures, and with it the inversion
invariance of the ambient and Levi measures.
`RationalDynamicSource.ambientHaar_self` and
`subgroupCompactOpenHaar_mass` give the three mass-one identities at the
original compact. `mul_mem_iff_of_weylRepresentatives` also gives the
factorization of the compact on Levi-times-radical products. The Laurent
bound is `LeviModel.exists_laurentExponent_height_bound` for the closed
matrix realization. The constant-term data and conjugation modulus are
the restricted characters of `constantTermData_restrictCharacter` and
`isConjModulus_restrictCharacter`; `rationalLeviXi_inv`,
`rationalHeight_inv` and `rationalLeviTranslationWeights` give the
inversion and translation properties of the weights. The last field, the
absolute integrability of the
double integral, is `rationalSemistandardFourierDoubleIntegrability`
applied with these same measures, weights and estimates.

These are the input estimates of the pointwise computation in Waldspurger,
*La formule de Plancherel pour les groupes p-adiques (d’après
Harish-Chandra)*, VII.1.2. The statement's page lists the sections of
Waldspurger that supply the estimates.
