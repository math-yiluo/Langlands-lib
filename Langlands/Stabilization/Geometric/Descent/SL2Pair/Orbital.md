# The orbital index of the quarter turn and shear

This specializes the orbital and elliptic sets of James Arthur,
*A stable trace formula I. General expansions*, §1, pp. 16–19, and
§2, p. 30, to the product of two split special linear groups of degree
two. The ellipticity argument uses the centralizer in *A stable trace
formula II. Global descent formulas*, §1, pp. 12–14.

`gammaOrbit` takes the single component of `globalGroup` and the
trivial central torus and character of `GlobalLocalization`. The global
group uses `Hilbert90Statement` and `RestrictedProductStatement`.
For a number field $F$ the section is the pair of the quarter turn
and upper shear. Assuming `JordanStatement`, the commuting factorization
has semisimple part $c$ equal to the quarter turn times the identity,
while the full section is nonsemisimple. `Component.semisimple_iff`
converts the representation criterion into geometric semisimplicity.
The localization on points agrees with `changeSection` and so carries
the two sections to the same explicit matrices over every completion.
This proves the local Jordan relations by applying the field statement
over the completions.

At finite places `placeComparison_localSection` identifies the image of
a diagonal section under the coefficient comparison with its localization
in the component. Membership in `splitLevels` thus puts both sections in
the compact subgroup `localLevel`. This gives the bounds outside any set
containing the infinite places. The central character is identically one,
so it kills the entire stabilizer. Together these facts give the data for
`RationalOrbit` and its classes in the height domain.

Over the rationals `quarterTurnOrbit` takes any $S$ containing the
infinite and dyadic places. Under `CentralizerStatement` the neutral
centralizer is reductive by transport from the model. The ambient group
is semisimple. Applying `TrivialQuotient.elliptic_of_isElliptic` to the
cocharacter test `elliptic_c` proves ellipticity with a common rank-zero
split component. Consequently `orbital_mem_Γell` puts the normalized
orbital index of this nonsemisimple section in the discrete elliptic
subset of any given distribution basis. This is a basis membership
calculation conditional on the four indicated statements. It does not
compute a distribution coefficient or fix a Haar normalization.
