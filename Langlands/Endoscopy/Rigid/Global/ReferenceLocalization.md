# The invariant of the localized reference pair

This module compares the global cocycle in the proof of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic representations* (2018), Proposition 4.4.1, with the stable conjugacy invariant used by `Rigid.invariant`.

For the fixed embeddings into the algebraic closures at the places, `rationalAtPlace` preserves Galois fixed points by restriction along the decomposition homomorphism. `completedIso_apply` proves that the completed twist on points commutes with these embeddings. After identifying the points on the base change by the pullback equivalence, this is naturality of the geometric isomorphism for the arrow of test schemes.

`CoverDiagram.ReferenceLift.atPlace` therefore gives a stable conjugate on the local rigid inner twist. Its conjugator is the local image $g_v$ of the projection of the original conjugator. The local orbit map is locally constant by smoothness and affineness of the completed group.

`projectedCocycle` represents the class obtained by localizing the covering torus cocycle and mapping it to the original torus. The square of the two torus inclusions and the two covering maps still commutes after base change. Applying it to the localized conjugation identity shows that the value of `projectedCocycle` in the group is
$$
g_v^{-1} z_v(w)\,\sigma(g_v), \qquad \sigma=\operatorname{pr}(w),
$$
where $z_v$ is the cocycle of the coherent local twist. Thus `map_projectedClass` proves equality with the local invariant for any equivariant map to the centralizer induced on points by the torus inclusion and preserving the indicated central subgroups. The theorem takes the surjectivity of the local band projections used to define `invariant` as a hypothesis. The equality holds already on representatives.
