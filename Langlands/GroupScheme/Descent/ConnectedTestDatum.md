# Čech data from compatible isomorphisms on connected tests

`ConnectedTestIsos` describes an isomorphism between each pair of pullbacks
to a connected locally Noetherian test, for maps to the covering scheme
with the same composite to the base. It requires compatibility with further
pullback and with composition for three maps to the covering scheme.

For an étale map from a locally Noetherian scheme, the double and triple
overlaps are locally Noetherian. `ConnectedTestIsos.overlap` glues the
isomorphisms on the open connected components of the double overlap using
the disjoint group-scheme Hom comparison. A map from a connected test to
the double overlap factors through the component it meets. The glued
isomorphism therefore gives the specified comparison on every connected
test by the restriction law. The three projections of each connected
component of the triple overlap then give the cocycle by the composition
law and the coherence of direct pullback. `ConnectedTestIsos.datum` packages
this as a group-scheme Čech datum.
