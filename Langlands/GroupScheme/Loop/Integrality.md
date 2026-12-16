# Reflection of integrality for loops

`Langlands.GroupScheme.Loop.IntegralityStatement` concerns an affine group
scheme over the power series disc of a commutative ring $k$. It asserts that
restriction from the disc to its puncture is injective on group points over
every coefficient $k$-algebra $A$. For every injective $k$-algebra map
$A \to B$, a loop over $A$ extends over the disc exactly when its image over
$B$ extends. In particular the induced map on the sets of right integral
changes of frame $G(A((t)))/G(A[[t]]) \to G(B((t)))/G(B[[t]])$ is injective.

This is an auxiliary statement for the cosets in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.1, pp. 38–39. It isolates the separation
argument behind that description. A Laurent series is integral if and only
if all its negative coefficients vanish, a condition detected by an injective
map on coefficients. Affineness makes this test applicable to the images of
all functions on the group. For two loops it applies to their relative
product $g^{-1}h$, the criterion for equality in the quotient. No local
triviality or surjectivity statement about torsors is included.
