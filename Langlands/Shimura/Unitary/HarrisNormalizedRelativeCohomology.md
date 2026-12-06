# Relative cohomology and normalized section cohomology

For division data, `normalizedRelativeToSectionCohomology` maps unitary
relative cohomology with automorphic tensor coefficients into group
cohomology with normalized complex section coefficients. The automorphic
factor is fixed at the finite level and has positive real scalar character
\(\chi\). The finite-dimensional real-group coefficient representation has
unitary differential and inverse positive real scalar character.

The form of a cocycle is a closed invariant section by
`HarrisNormalizedCochainForms`. Composing with the group cohomology map of
`HarrisNormalizedSmoothCohomology` kills coboundaries because the two
differentials agree on sections. This defines the map on the relative
cohomology quotient.

If a class maps to zero, its invariant closed form vanishes in degree zero
or has an invariant primitive in positive degree. At a chart with the
chosen real sign frame, the lattice action on the coefficient coordinates
agrees with rational transport because the lattice embedding is conjugated
by the real representative. Thus the evaluated primitive is invariant for
the chart lattice. The inverse ball form comparison recovers a unitary
relative primitive on that chart. In degree zero it recovers the zero
cochain. Summing the chart maps through their inclusions in the finite
family shows that the family restriction of the class vanishes.
`harrisAutomorphicChartFamilyRestriction_cohomologyMap_injective` then
gives injectivity of the normalized comparison.
