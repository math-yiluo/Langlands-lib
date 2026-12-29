# Étale presentation at a geometric Picard parameter

This construction addresses the Deligne–Mumford conclusion of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.5.5
(p. 62), using rigidification as in §§4.5.6–4.5.7 (pp. 62–63).
`parameterDeligneMumford` assumes a fixed algebraically closed parameter
field, smooth affine coefficients, a framed and an unframed Picard
representation, and `HasLocallyConstantSections` for the specialized
group. Establishing these hypotheses in terms of the root datum and the
curve is a separate question.

The chart `etaleChart` is obtained by choosing a family whose orbit map
is étale and surjective. The underlying family after forgetting the frame
is the chart object. By `orbitFiberIso`, pulling this chart back along
the smooth atlas from the universal framed torsor gives precisely that
orbit map.

To test the chart over an arbitrary object $Q$ on $T$, use the scheme
diagonal to represent the point fibre by a scheme $P$ over $T$. The
smooth atlas gives a smooth surjection $Z\to T$ together with a lift to
the original atlas and an identifying isomorphism. Pullback of the two
fibre representations and transport along this isomorphism identify
$P\times_T Z\to Z$ with a base change of the orbit map. Étaleness and
surjectivity descend along $Z\to T$. This proves the required atlas
property and, together with the stack and diagonal results, the
Deligne–Mumford property.
