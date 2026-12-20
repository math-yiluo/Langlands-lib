# Comparing étale coordinates

`EtaleCoordinates` isolates the pointwise properties of a scheme presented
by a split model in torsor frames. Its charts are natural under restriction.
A constant change of frame acts through a specified endomorphism of the
model. Pullback of these data uses the composition isomorphism for `Over.map`
and the adjunction for pullback of over-schemes.

For two such presentations with the same model and transition rule,
`EtaleCoordinates.existsUnique_iso` compares them canonically. In a frame,
take the inverse of the first chart followed by the second. The two change
rules make this formula independent of constant changes of frame.
`EtaleRightTorsor.descendValues` then produces a morphism. The same argument
in the opposite direction supplies its inverse. The compositions are the
identity on all framed points, which suffice for equality of morphisms by
étale locality. This also proves uniqueness. The construction derives the
comparison directly from descent, so it requires no extra coherence axioms
on the transition endomorphisms.
