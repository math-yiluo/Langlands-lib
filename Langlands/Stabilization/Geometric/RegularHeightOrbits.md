# Regular orbits in the central height domain

The evaluations in Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, pp. 39–41, (3.10)–(3.12′), involve orbital integrals of
Levi tests. Here the tests belong to the Hecke space with prescribed central
character on the height domain for a finite set of places containing the
infinite places. Strong regularity is required at each place. The results
apply to the entire space without a tensor decomposition of the test.

## Compactness

`height_closedEmbedding` identifies the map from the centralizer quotient
of a lift $x$ to its orbit as a closed embedding. After the closed inclusion
of the height domain into the full component product, it is the composite
of `orbitProduct` and the product of the local orbit embeddings. The
homeomorphism uses central height correction. The local embeddings use
closedness of the regular orbits.

For `height_bound`, intersect a compact set of representatives with the
component of $x$ and project it to each place. If a conjugate of $x$ is a
central translate of such a representative, `bounded_translates` puts the
local central factor in a compact set. The estimate uses the real normed
space structure at infinity and the norm of the finite completion at a
finite place. Multiplying these compact bounds by the compact projections
and taking their finite product bounds every such conjugate. Pull this
bound back by the closed embedding. For a function of compact support
modulo the centre it contains the nonzero locus of the orbit function,
hence also its closure. This proves `height_compact`.

## Evaluation

Componentwise smoothness gives continuity on the height domain. The orbit
function is thus continuous and compactly supported. Any regular quotient
measure is finite on compacts, giving `height_integrable`. This proves
convergence independently of a choice of orbital basis. `heckeIntegral`
uses additivity of the convergent integrals and scalar linearity. Its
value is the original ordinary orbital integral of the lift. If the support
misses the orbit modulo the centre, every integrand value is zero. The
singleton containing this orbit witnesses `SupportedOver` for its
semisimple class. These results concern ordinary regular orbits and
supply no choice of the relative scales in a stable sum.
