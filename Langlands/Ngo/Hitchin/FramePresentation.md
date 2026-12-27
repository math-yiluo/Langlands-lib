# The universal framed torsor presents the unframed stack

This is the atlas calculation behind the change of framing in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and Proposition
4.5.7, pp. 62–63. It applies over a parameter scheme $A$.

For a `MarkedTests` family with test functor $L$ and mark $m$, call a
framed torsor $P$ over $U$ `Universal` if the framed groupoids are thin
and every framed object is isomorphic to the pullback of $P$ along a unique
map to $U$. For an unframed torsor $Q$ over $T$ the scheme `frameSpace`
is the pullback of its total space to $T$ along $m_T:T\to L(T)$.

`frameSpaceIso` identifies this scheme's functor of points with the point
fibre of the unframed object underlying $P$ over $Q$. On a test over $T$,
a point of the fibre includes both a map to $U$ and an isomorphism from
the restricted universal torsor to the restricted $Q$. Transporting the
frame along the isomorphism gives a frame of the latter. Conversely each
frame makes that same restriction of $Q$ into a framed object, so
universality recovers the map and thinness makes the preserving isomorphism
unique. `eval_bijective` uses the pullback point equivalence and the slice
adjunction to express this frame as a point of `frameSpace`. Naturality
follows by compatibility of frame transport with restriction and with the
comparison between iterated and direct pullback.

When the group scheme is smooth affine, the torsor is affine and smooth
surjective by descent of smoothness using its shear isomorphism. The same
holds after restriction to the mark. This proves `MarkedTests.presentation`.

For a `RigidifiedRepresentation` of the framed $J_a$-torsors,
`universal_framed` uses naturality of the classifying point, the universal
property and thinness. With $J$ smooth affine, `presentation` and
`parameterAtlas` give a smooth surjective presentation of `parameterStack`
by the representing scheme, locally of finite type by smoothness. The
calculation presupposes the rigidified representation. It gives the atlas
and its point fibres without asserting an equivalence of quotient stacks.
