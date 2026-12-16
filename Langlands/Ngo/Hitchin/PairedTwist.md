# Comparing the twists and Hitchin bases of paired groups

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §4.18, p. 89, deduces an identification of the two Hitchin bases
from the identification of characteristic schemes for paired groups. The
toral isomorphism over this identification also appears at the start of the
proof of Proposition 4.18.1. This module gives the construction starting from
the equivariant isomorphisms over the curve.

## Equivariant isomorphisms

Let `C` and `C'` over `Y` carry scalar dilations. Suppose `i : C ≅ C'` has
equivariant forward map. The inverse is equivariant by cancelling the forward
map. For any line bundle `D` over `Y`, `Dilation.Equivariant.mapIso` identifies
any two models of the respective twists using these maps in opposite directions.

To verify the identities, `points_map` first identifies the action of a
twisted map on a test scheme with postcomposition on the whole family of
coordinates. This follows by restricting the image of the universal point.
Thus there is no need to choose a global frame on the test scheme. The inverse
laws, preservation of composition and preservation of commuting squares all
follow by checking every coordinate and using the respective identity on the
original maps.

## Sections and cameral covers

For `X` over `B`, a coefficient isomorphism over `X` induces `baseIso` by
applying Yoneda and restricting along the functor sending a test `S` to
`S ×_B X` over `X`. `pairedBaseIso` uses this construction on the scalar
twists. If both section functors have representing schemes, full faithfulness
gives `representedBaseIso` between them. Evaluating its Yoneda image at the
identity shows that the forward map classifies the first universal section
followed by the coefficient isomorphism. The classification formula gives
`evaluation_representedBaseIso`.

Given in addition a toral isomorphism `j` commuting with the two toral maps
via `i`, `pairedCameralIso` applies the map of pullbacks to `j`, the identity
of `S ×_B X`, and `i`. All three are isomorphisms. The second projection
makes the comparison an isomorphism over the family of curves, and the first
projection gives `pairedCameralIso_lift`. For a commuting square before
twisting, `pairedTwistedCameralIso` first twists all four equivariant maps
and then takes the comparison of pullbacks. The Picard stack homomorphism
of Proposition 4.18.1 requires further data on regular centralizers.
