# Projecting the connected centralizer roots

For the geometric normalizer words in Mœglin–Waldspurger I.6.3(13),
we use the description `HasDiagramCentralizerRoots` of the centralizer
at a point $\epsilon$ of the quotient torus and assume the twist preserves
the base. For each indivisible restriction $r$, `normValue` evaluates
the character from `orbitAt` at $\epsilon$. It is defined even when the
centralizer has no root in that direction.

`centralizerIndex` chooses an ambient lift of the given centralizer root
and projects it to the indivisible restriction. `centralizerIndex_eq`
characterizes this image independently of the choice. The original
root is either $r$ or $2r$ as a functional on the fixed lattice.

A lift of $r$ has no half-root, whereas any lift of $2r$ has a half-root.
By `norm_eq_of_over`, their norm characters coincide. The sign test for
membership in the centralizer therefore gives the two equivalences
`centralizer_single` and `centralizer_double`. The root $r$ occurs
exactly at norm value $1$, and $2r$ occurs exactly when the restriction
is multipliable and the norm value is $-1$. For the converses we use
the chosen lift of $r$ and a lift supplied by multipliability,
respectively. In characteristic zero the values distinguish the two
cases, so the projection is injective.

A common chamber cocharacter suffices for compatibility of positive
halves. With this compatibility and the action on the fixed lattice,
`centralizerProjection` gives an equivariant map of oriented root sets.
