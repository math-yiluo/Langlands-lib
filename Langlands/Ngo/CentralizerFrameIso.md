# Centralizers in a frame

This is a functorial calculation for the stabilizer description of \(I\)
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1, p. 29.
It applies to a twist of a group over a field and every Lie point on a
framed test scheme \(T\).

`TwistedGroup.centralizer_range` compares two subgroup functors in the
same group over \(T\). On the split side one uses the comparison between
successive pullbacks and a single pullback. On the twisted side one
uses the group chart. To compare membership, pull the frame to an
arbitrary scheme over \(T\). The range of each stabilizer inclusion
consists of the elements fixing the corresponding Lie point.
`splitLieFrame_natural` identifies the restricted Lie points and
`splitLieFrame_adjoint` identifies the two fixed point conditions.

Both Lie schemes are affine over their respective bases, hence separated.
The centralizer inclusions are therefore closed subgroup inclusions.
Equality of the two subgroup functors gives the group scheme isomorphism
`TwistedGroup.centralizerIso`.
