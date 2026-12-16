# Comparing scheme torsors with presheaf actions

Let \(G\) be a group scheme over \(S\). For an `FppfTorsor G` called
\(P\), `points` is its lifted functor of points on schemes over \(S\).
It is an fppf sheaf by subcanonicity. `pointsAction` uses the given
left action on each test scheme. Its difference element taking \(p\)
to \(p'\) agrees with `torsorDiff` by uniqueness.

In the other direction, `PresheafTorsor.Action.realize` assumes a
representation of a presheaf with simply transitive action by a scheme
whose structure morphism is flat, locally of finite presentation and
surjective. It equips the representing scheme with the action from
`RepresentedPresheafTorsor`. The same construction applies to a
`SmoothAffineModel` since smoothness supplies the first two properties.
For the natural representation of `P.points`, `realizePoints` identifies
the resulting torsor with \(P\) by the identity on its underlying scheme.
Equivariance follows from the characterization of the represented action.

`pointsMapEquiv` identifies arrows \(P\to Q\) in the torsor groupoid
with equivariant natural transformations between their point presheaves.
Full faithfulness of the lifted Yoneda functor gives a unique scheme
morphism from such a transformation. Evaluating equivariance on lifted
points proves equivariance of that morphism. `EquivariantMap.toHom`
then gives its inverse as an isomorphism of torsors.

These are internal comparisons of two presentations of the same action.
The construction from presheaves assumes representability and the stated
properties of the structure morphism.
