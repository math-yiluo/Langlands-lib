# The Picard diagonal from frames

Fix a field-valued parameter $p$ and a mark. Suppose $J$ is smooth and
relatively affine and the framed classes admit a `RigidifiedRepresentation`
$E$. We derive geometric consequences of the change-of-frame presentation
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), under these hypotheses.

For two unframed objects over $T$, `frameDiagonalIso` identifies their
isomorphism presheaf on schemes over $T$ with that of the associated
frame torsors with equivariant maps. Indeed the components of the
comparison are fully faithful. `presheafHomIso` transports arrows using
the pullback isomorphisms, and restriction along the iterated slice
functor gives the required diagonal comparison.

The marked group is affine by base change. The framed group is separated
since it is a group scheme over a field. Thus `quotientAffineDiagonalStatement`
applies. Composing the representing isomorphisms with the inverse
diagonal comparisons yields `parameterAffineDiagonal`. Combining this
scheme diagonal with fppf descent and the smooth surjective presentation
by the universal framed family gives `parameterArtinStack`.

Finally `frameQuotientStack_homeomorph` applies the theorem on underlying
spaces of fibrewise equivalences. Its map on points is induced by the
same comparison of stacks. All conclusions concern the Picard stack
over the chosen parameter field.
