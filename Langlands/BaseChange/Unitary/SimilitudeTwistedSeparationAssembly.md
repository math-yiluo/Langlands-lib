# Twisted spherical separation from ordinary spherical separation

This module implements a reduction of the twisted trace and separation argument
in Labesse (1990), pp. 526–527, Proposition 7′ and the discussion following it.
`ExtendedLeviTwistedSeparation` extracts the root data clause of
`UnramifiedSimilitudeTwistedSphericalSeparation` for a standard Levi and its
scalar extension. The upper shape is a parameter with an equality identifying
it with the extension. The norm and the cyclic action are the concrete ones
constructed in `SimilitudeNormComparison`.

`extendedLeviTwistedSeparation_of` takes the existence of both systems of root
coordinates from ordinary elementary trace weights. For each pair of systems,
it applies `NormComparison.twistedSphericalSeparation_of_grading`. The Jacquet
statement, compact subgroup exhaustion, Iwasawa decomposition, commutativity of
the diagonal torus and continuity of the generator supply its structural
hypotheses. `SimilitudeTwistedRegularLevel` supplies stable elementary levels at
regular points with regular norm. `SimilitudeNormDensity` identifies the
resulting density times the upper half-modulus with the base elementary factor
at the norm. `SimilitudeCyclicGrading` gives the permutation of the Jacquet
pieces that leaves only fixed Weyl labels in the twisted trace. The ordinary
weight and separation assumptions are used on the upper Levi.

`unramifiedSimilitudeTwistedSphericalSeparation_of` makes the same argument
for the full groups and specializes the Levi result to the extended shape.
The defining formulas for both actions and norms give the compatibility
equalities. The conclusion is conditional on the two ordinary statements.
