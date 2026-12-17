# Group actions on a line bundle twist

The constructions of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.2, pp. 57–58, and §4.5, pp. 60–61, use actions on spaces after
twisting by a line bundle. This module gives the common construction for
a group scheme acting on the original space and commuting with dilation.

Let $H$ act on $C$ over $Y$ and let $T$ be the twist of $C$ by a line
bundle on $Y$. `Dilation.Commutes.action` defines the action of $H$ on
$T$. In every frame over a test scheme, use the original action on the
coordinate of the point of $T$. Commutation with dilation gives the
change of frame identity. Applying this construction to both projections
from $H\times_Y T$ gives the action morphism. The coordinate formula
`action_chart` holds after arbitrary restriction.

`LineTwist.chart_ext` detects equality by testing all framed maps,
using the description of a twisted point as a compatible family of
coordinates. In these coordinates the identity and multiplication laws
reduce to those on $C$. The same test shows that twisting a morphism
which is equivariant for dilation and invariant for the action of $H$
preserves its invariance.
