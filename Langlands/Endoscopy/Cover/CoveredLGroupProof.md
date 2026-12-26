# Proof for the L-group of a central character

This proves `CoveredLGroupStatement` for the twists of Kaletha (2.6.1),
including the central comparison in (2.6.3). The character assertion is
`represents_unique` and `represents_pow` from `TorusProof` applied to the
Galois module of the algebraic fundamental group. The proof of the group
assertions works for any module and ordinary extension as in `DualExtension`.

The map `forget` identifies the underlying space of the twist with the
ordinary L-group. Under this identification the inclusion and projection
are the original functions. Thus the inclusion remains a closed embedding,
the projection is an open quotient map and the image is the kernel.
Local constancy gives continuity of the analytic cocycle. Pulling this back
to the parameter source and composing with the centre map gives continuity
of the extra factors in multiplication and inversion. The ordinary
splitting remains a continuous section. Its product in the twisted law
has the prescribed central factor by the original homomorphism equation.

`transition` multiplies on the left by the image of $c$ evaluated at the
projection. Projection is unchanged, so multiplying by the inverse there
undoes the map in both directions, continuously. To compare products,
move the second cochain value past the first element of the ordinary
L-group using `DualExtension.action`. The remaining identity is precisely
`IsTransition`. The image of $c(1)$ is trivial by evaluating the resulting
homomorphism at the identity. Thus the map fixes the dual group. The
coordinate formula implies uniqueness by extensionality.
