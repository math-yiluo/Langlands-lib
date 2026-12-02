# Pinching diagrams of a nodal normalization

`NodalNormalization.pinchingOverField` takes the normalization
components, their morphisms and the rational branch points of
`NodalNormalization` as a `Pinching` datum. The equalizer
`isPinching_overField` follows from the equalizer fields of the
normalization. In the existence part, evaluate on the whole
\(\operatorname{Spec} k\) when the branch maps into the chosen open.
This is restriction of evaluation from the preimage of that open
along the node.
[Nodal normalization](../NodalNormalization.md)

`NodalNormalization.pinching` forms the datum on \(X\times_k T\) for
a \(k\)-scheme \(T\). Each branch map into a base-changed component
is the pullback lift of a branch point composed with \(T\to\operatorname{Spec} k\)
and the identity of \(T\). The two composites into \(X\times_k T\)
agree by their projections. The corresponding node map is a section
of the projection to \(T\).

`pinchingToField` records the projections to the datum over \(k\).
`pinchingMap` records the maps for a change \(T'\to T\) of test
schemes. Their compatibility with component and branch maps follows
by the two projections of the fibre products. These diagrams let the
function equalizer and the twisted modules be compared along the
actual maps of the base-changed schemes.
[Functoriality of the twisted modules](Pullback.md)
