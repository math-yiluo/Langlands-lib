# Changing the base of a patch with sections

Consider $b:T\to S$ and a left action of the group scheme $G$ on $Z$
over $S$. `QuotientObject.pullbackFunctor` pulls back the torsor and
its equivariant map along $b$. Given a span over $T$, the functor
`Patch.BaseChange.viewPairs` takes matching pairs for $G_T$ acting on
$Z_T$ to matching pairs for $G$ acting on $Z$ on the same span over $S$.
This functor is an equivalence. `restrictPairsIso` identifies pullback
followed by restriction and `viewPairs` with direct restriction to the
composite span, naturally on global pairs.

The argument extends `TorsorPatchBaseChange` internally. On a single
piece, `EquivariantMap.transportEquiv` transports a map along a group
isomorphism and an intertwining isomorphism of targets. The compatibility
of the canonical target comparison with the action gives `legEquiv`.
To check agreement after transport, project the original matching
equality to $Z$. Conversely, two maps into $Z_T$ are equal if their
projections to $Z$ and to $T$ agree. The latter projections coincide
because the maps on both pieces are over their bases. This proves
bijectivity on matching sections for a fixed patch. Since transport
commutes with precomposition, the equivalence on torsor patches lifts
to the pairs. The pullback projection identities verify that the two
components of the comparison on global torsors preserve the sections.
