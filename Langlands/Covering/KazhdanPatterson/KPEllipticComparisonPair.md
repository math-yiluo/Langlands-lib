# Elliptic pairs for the local trace comparison

`kpEllipticComparisonPair` proves `KPEllipticComparisonPairStatement`. Assume the local hypotheses of `KPEllipticStarTestStatement`, including a characteristic-zero nonarchimedean local field, the Hilbert pairing or its inverse, the torus formula, local splitting data and an irreducible admissible essentially square-integrable linear representation whose scalar character kills the roots of unity.

For **prescribed** Haar measures on the linear group and both centers, there is a `KPComparisonPair` with nonzero linear trace whenever the first auxiliary condition is inactive. The second auxiliary condition may be active. The covering function projects to the regular elliptic locus with determinant a power of the specified degree.

## Derivation

The matching functions from `kpEllipticStarTest` have regular elliptic support downstairs and after projection upstairs. For each nonelliptic element the orbital integrands vanish pointwise by invariance of regular ellipticity under conjugation. This proves the orbital vanishing conditions of `KPComparisonPair`. Regular elliptic support also gives vanishing over the nonregular locus.

Write the covering center measure in the star construction as a scalar multiple of the prescribed measure, using uniqueness of Haar measure. `kpTrace_centerAverage_rescale` moves this scalar into the covering function. This preserves the central averages for every compatible character and retains the support conditions. The linear function and its nonzero trace are unchanged. The supercusp condition is vacuous under the hypothesis on the first auxiliary place.
