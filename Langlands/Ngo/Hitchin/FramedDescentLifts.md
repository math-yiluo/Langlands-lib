# Projecting a family of frames to one torsor

To descend a rigidification as in Ngô, *Le lemme fondamental pour les algèbres
de Lie* (2010), §4.5.6, suppose a torsor `Z` and identifications of the local
torsors with its pullbacks are given. The following projection formulas follow
from scheme pullback and the descent equation.

For a local framed torsor `P` over a parameter map `a`, `localFrame` composes
its frame with the identification and the pullback projection to `Z`. It lies
over the global mark precomposed by `a`. If `Z` has a global frame, equality
of this projected lift with the restriction of that frame makes the local
identification frame-preserving, by the pullback property. `localFrame_map`
computes the projection when the identification itself comes by restriction
of an arrow on the global test.

`localFrame_natural` shows that restricting further and using the pullback
comparison just precomposes the projected frame with the new parameter map.
The two projection identities used are the one for restriction of an arrow
and the one for comparison of iterated and direct pullback.

`ComparisonSquare` writes the overlap equation with both target pullbacks
identified with a single pullback. The equation follows from commutativity of
a morphism of descent data by composing with the second comparison. By
`localFrame_overlap`, the two composite projections coincide when the
transition carries one frame to the other. `Matching.compatible` applies this
to a morphism from the descent datum of a matching family under thinness to
the canonical datum of `Z`. Thus these projected lifts satisfy exactly the
pairwise equalities for gluing scheme maps.
