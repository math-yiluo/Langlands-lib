# Integral directions of the common rational torus

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, §16.1, p. 150, indexes the vertices of the local
weight by rational parabolics with a given Levi. In order to compare this
indexing to chambers, one needs the integral directions in
`IntegralLeviFaces` to act as rational cocharacters of the same torus.
The module derives this comparison for `LocalLevi`.

`direction` pairs a rational cocharacter after scalar extension with all
geometric characters in the Levi coordinates. Invariance follows from
Galois equivariance of the pairing, compatibility of the action on
characters and surjectivity of the chosen Galois quotient.
`directionEquiv` is bijective by injectivity of base change, perfection
of the split pairing and `LocalModel.exists_direction_of_weight`.
In particular this keeps the evaluations on all characters even if the
roots fail to span the character space.

`geometric_maximal` transports maximality of the ambient pinned torus
along the given isomorphism. `ambient_roots` computes its roots in the
Levi coordinates by restricting them along the same isomorphism, using
`mem_roots_comp_iff` and the compatibility of character coordinates.
`levi_root_iff` recognizes the Levi roots by their original indices.
Finally, if the embedded Levi represents the centralizer of `torusMap ν`,
then `zeros_of_centralizer` identifies its index set with the roots on
which the corresponding direction vanishes. This follows by extending
the representing map to the separable closure and applying
`dynamicCentralizerRoots` with the two root descriptions.
