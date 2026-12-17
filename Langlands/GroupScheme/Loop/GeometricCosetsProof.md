# Comparing connected components through the framing map

`geometricCosets` applies `fieldCosetComparison` over the algebraically closed
field. Since the coset topology is induced along the resulting bijection, the
bijection is a homeomorphism $e$. In particular it is a quotient map and all
its fibers are connected singletons. The preimage of the component of $e(x)$
is therefore the component of $x$. For finite type stages, openness follows
by pulling back the open component given by `geometricComponents`.

By `geometricContinuity`, the natural transformation `translateNat` induced by
a fixed loop over the ground field acts continuously on geometric points.
The structure map of the ground field as an algebra over itself is the
identity, so this action evaluates to translation by the given loop.

For a commutative group scheme, choose representatives of two cosets.
`translate_ofCoset` identifies translation of the second coset by the first
with the action of the first representative on its framed torsor. The induced
topology gives continuity of left multiplication. Commutativity gives the
other variable. Finally the connected fibers of $e$ give bijectivity of the
induced map on connected components. The component group uses precisely this
quotient of the coset space, and surjectivity of its projection gives
uniqueness of the bijection with the specified values.
