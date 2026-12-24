# Alignment of the original Levi after integral repositioning

In the passage to common representatives in Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §5.4, pp. 153–155, the comparison of
the Levi factors must be compatible with that of the ambient groups.
`DiagramAmbientRestriction.originalLevi` maps the lower group of a
matching construction to the original ambient centralizer. It uses the
rational alignment chosen in that construction. `aligned` supposes a
geometric isomorphism of the lower group with the original neutral Levi
centralizer whose square with the two ambient embeddings commutes. It
shows that a geometric ambient comparison also exists for `originalLevi`.
In particular the rational alignment need only satisfy the stated torus
transport, as is useful after placing an integral torus.

First `target_eq` compares the two torus charts. The fixed cocharacter
map is injective, so their values coincide on all cocharacters of the
split torus. In `inner`, compose the geometric isomorphism on the Levi
with the torus isomorphism in the transport condition. Its restriction
is the target torus map, by the inclusion square and the identity of
composite cocharacter maps in the matching construction. The inclusion
of the original Levi can be cancelled since it represents a centralizer.

The transport condition now makes the two comparisons agree on the
torus after an inner correction. Their difference fixes this torus
pointwise. The identity Weyl element supplies the adjoint point by the
pinned Weyl criterion, and algebraic closedness gives an inner conjugator.
Combining the two conjugations gives the claim of `inner`. Finally
`aligned` maps the conjugating point into the ambient centralizer and
composes the inverse ambient comparison with that conjugation.
