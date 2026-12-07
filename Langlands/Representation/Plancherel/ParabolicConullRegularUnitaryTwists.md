# Conull normalizer-regular twists on a represented Levi

`exists_openConullRegularTwists` fixes a parabolic root presentation with Levi
scheme `M` in a connected reductive group, a nonzero smooth complex
representation of its literal Levi with a central character, and a Haar
measure on the unitary unramified characters of `M`. It gives an open
conull set of unitary characters whose twists are normalizer regular.

The proof uses the finite normalizer representatives and central-character
tests of `ParabolicDenseRegularUnitaryTwists`. Each representative outside the
Levi moves a central point as detected by a rational norm character. For each
such point, equality of the two twisted central-character values would force
the zero of a nonzero regular function. Each nonvanishing locus is open and is
conull by `ae_rationalUnitaryRegularRestriction_ne_zero`. The finite
intersection is conull, and `isNormalizerRegular_of_centralCharacter` turns the
tests into normalizer regularity.

This is the measure-theoretic form of the normalizer-regularity condition used
in Waldspurger, *La formule de Plancherel pour les groupes p-adiques* (2003),
§IV.2 and Proposition V.1.1, printed p. 289. The central-character tests follow
the finite-representative method of the Library's dense-open version.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)

Source `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
