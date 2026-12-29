# Change of test for the quotient object

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), presents the Picard stack by changes
of frame. Fix a field-valued parameter, smooth coefficients and a
`RigidifiedRepresentation`. This module realizes the map of total spaces
under a change of test $f:S\to T$ as an isomorphism between the quotient
object of $f^*Q$ and the restriction of the quotient object of $Q$.

First consider torsors $L$ on $S$ and $P$ on $T$ for the pullbacks of
one group. A map of total spaces over $f$ factors through $f^*P$ by the
pullback adjunction. To prove this factor equivariant it suffices to
compute, on every test, the scalar carrying the image of a point $v$ to
the image of $g\cdot v$. If this scalar is $g$ in the original group,
the two points differ by the required element of the pulled-back group.
`pullFrameArrow_smul` checks the comparison of the two group pullbacks
by projecting to the original group.

For the frame torsors, `scalar_total` identifies that scalar with the
frame difference by evaluating the universal frame. Transfer preserves
frame differences, so the criterion applies. The resulting equivariant
map is an isomorphism of torsors, `frameTransferTorsor`. Its projection
to the original total space is `frameTransfer`. Finally the chart point
of the universal lift recovers the map to the framed group, and transfer
preserves that point. Hence the torsor isomorphism gives the arrow
`frameTransferQuotient` in the quotient groupoid.
