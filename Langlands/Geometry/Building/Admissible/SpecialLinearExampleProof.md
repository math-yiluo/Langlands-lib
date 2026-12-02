# The diagonal torus of `SL₂` in reduced and enlarged buildings

The theorem `Langlands.Geometry.Building.specialLinearDiagonalTorusExample` proves
`SpecialLinearDiagonalTorusExampleStatement`. It applies to the two building data supplied by the
valid assignment over the given local field. The diagonal torus is maximal split in `SL₂`, so the
assignment gives a target chart for it. In the source the chosen maximal split torus maps
isomorphically to the diagonal torus itself, and the reduced apartment and building are singletons.

## Reduced apartment obstruction

The real common annihilator of the target roots is zero. Its integral generators annihilate all
relative roots of a semisimple group and therefore vanish by
`IsSemisimple.cocharacter_eq_zero_of_annihilates_relativeRoots`. The single off-pivot coordinate of
the diagonal torus gives a nonzero real cocharacter of the source. In the chart provided by a
hypothetical reduced admissible map, the map of tori is a closed immersion because its composite
with the target chart torus inclusion is a closed immersion. It sends the chosen cocharacter to
a nonzero vector, whose class in the target translation space is still nonzero. The apartment
equivariance axiom would make that vector fix a target apartment point, since its source
translation fixes the unique source apartment point. Cancellation in the affine action gives the
contradiction.

## Enlarged maps and adapted pairs

Restriction evaluation along the source torus isomorphism identifies its real cocharacters with
its central factor. The source action on that factor is addition of the signed character
valuation under this identification. The factorization through the centralizer of the chosen
target chart torus and `cocharacterMapReal_centralizerTranslation` identify the target action on
the chart with translation by the image of the same valuation vector. The central factor of the
semisimple target is zero because its rational characters are trivial.

For each target apartment origin, the map takes the central coordinate of a source point, reads
it as a real cocharacter, and translates the origin by the image of that cocharacter. The two
action formulas give equivariance on rational points. In each source chart, adding a
cocharacter to the point adds its image to the target chart coordinates. This proves the
apartment condition of enlarged admissibility.

Take the source point with central coordinate zero. Each target origin lies in the required torus
locus, and the formula for the map sends every translate of the source point in any source chart
to the corresponding translate of the origin. The normalizer orbit stays in these translates
because every source point is determined by its central coordinate. Equivariance gives both the
normalizer compatibility in the source chart and the inclusion of stabilizers at every translate.
These are the conditions of `IsAdaptedPair` for the identity inclusion of the split component.

Translating the first origin by the image of the nonzero cocharacter gives a second origin with a
distinct reduced coordinate, by injectivity of the target apartment chart. The two maps take
different values at the chosen source point. A central translation preserves the reduced
coordinate, so it cannot relate these maps.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Example 14.0.3 (printed p. 491,
PDF p. 522) gives the diagonal-torus construction. Definition 14.5.1 and Remark 14.5.2 (printed
p. 500, PDF p. 531) describe the adapted conditions used here. Proposition 14.6.2(1) (printed
pp. 503–504, PDF pp. 534–535) explains the dependence on the choice of origin. The reduced
obstruction above uses the apartment condition in Definition 14.0.1. The source is registered as
`kaletha-prasad-2023-bruhat-tits-new-approach`.
