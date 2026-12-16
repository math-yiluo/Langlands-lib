# The affine Grassmannian functor

For a group scheme \(G\) over \(\operatorname{Spec} k[[t]]\),
`Langlands.GroupScheme.Loop.grassmannian G` sends a commutative \(k\)-algebra
\(A\) to the isomorphism classes of framed torsors `Grassmannian G A`
defined in `Langlands.GroupScheme.Loop.Framed`. This is the functor of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39, on a
single disc. Here the result concerns functoriality alone.

A coefficient map \(A\to B\) induces maps of discs and punctured discs
in the reverse direction by `Spec`. Pulling back the framed torsor
therefore gives a covariant map of classes `mapGrassmannian G f`.
The two maps of schemes respect identities and reverse composition by
functoriality of the coefficient rings and `Spec`.

For the identity, the comparison of acting groups agrees with the
identity base change isomorphism by testing its two projections.
`FppfTorsor.pullbackId` then compares the torsors. For composition,
`changeGroupPullback` moves a change of acting group past a pullback.
`changeGroupTrans` combines adjacent changes of group, and
`pullbackComparison_assoc` identifies the resulting isomorphisms of
acting groups. This lets `FppfTorsor.pullbackComparison` compare the
iterated pullback to the direct one.

Both comparisons preserve the punctured section. Its projection to the
original torsor is computed by `map_frame_fst` and the map of punctured
discs. Its projection to the new disc is determined by the structure
map. These checks give `Framed.map_id_rel` and `Framed.map_comp_rel`.
Quotient induction turns these isomorphisms into the functor laws.
