# Projection of root points from a simply connected derived cover

Let $C\xrightarrow{\pi}D\xrightarrow{d}G$ be a simply connected derived
cover over a field $k$. For split pinnings of $C$ and $G$,
`RootPointMap.exists_projection` gives a point $g\in C(k)$ and a comparison
of root points whose group homomorphism is
$$
y\longmapsto d(\pi(g y g^{-1})).
$$
The map is over the identity of $k$. It respects the based indices, Cartan
pairings, coroot values and inclusions of the matched root subgroups on
rational points. The simple root vectors may still require rescaling.

`ofTorusIso` constructs a comparison from a group homomorphism with a
commuting square on the pinned tori, where the torus map is an isomorphism
and the based root datum equivalence acts on characters by pullback along
its inverse. Transposition identifies the map on cocharacters, so the square
gives the identity on coroot values. The root subgroup assertion follows by
`RelativeRoot.comp_mem_subgroup_of_transport`. Applied to the based conjugacy
of split pinnings, this gives `exists_conjugation`.

`projection` uses the derived cover pinning on the preimage of the ambient
torus. Its root pullback and coroot pushforward identities identify the
Cartan pairings. Its commuting square gives the required coroot values. A
point in a cover root subgroup is the value of a linked root parametrization.
By `derivedCoverRootEquivariance` the projection of that parametrization is
equivariant for the ambient torus with the corresponding root, and hence its
values lie in the matched subgroup. Finally, composing a based conjugation on
$C$ with this projection gives the result for the supplied pinning of $C$.
