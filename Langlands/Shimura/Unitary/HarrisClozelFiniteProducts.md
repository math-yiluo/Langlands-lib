# Matching above a rational prime

Fix a rational prime $q$ and an enumeration of the places of the totally real field $E$ above it. `finiteDivisionMeasure` and `finiteUnitaryMeasure` transport the products of the chosen measures over those places to the two rational local groups. `finiteUnitaryProduct` similarly multiplies the unitary test functions in these coordinates. It preserves local constancy and compact support when the factors over $q$ satisfy both conditions.

`IsMatchingAbove` asks for stable matching on each factor over $q$ for every regular rational unitary element. Its division function at a place of $E$ is `finiteDivisionProduct`, formed from the functions at the places of the CM field above it. The condition is independent of the enumeration by construction.

## Origin and proof

`finiteProducts_matching` specializes `isMatchingAt_finite` to these families. Assume the division group over the CM field and the rational unitary group are connected reductive and the chosen factor measures are Haar. Adelic unimodularity gives right invariance on both sides, using the rational adelic equivalence on the division side. `primeProductMeasure_haar_rightInvariant` then gives the Haar property of both transported measures and right invariance on each factor. This supplies the hypotheses of `isMatchingAt_finite` and gives `IsMatchingAt` for the two products whenever `IsMatchingAbove` holds. The regularity assertion for the unitary product uses `primeProductTest_regular`.
