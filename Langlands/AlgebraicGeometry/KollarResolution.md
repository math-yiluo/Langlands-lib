# Resolution by a blow-up sequence

`KollarResolutionStatement` states the existence of the blow-up sequence
of Kollár's Theorem 36(1)–(3) for a finite-type complex scheme. The final
scheme is smooth over $\mathbb C$, and the composite is an isomorphism
over the smooth locus. The open inverse image of the smooth locus is
the complement of the boundary, expressed by
`IsStrictNormalCrossingsComplement`. This condition describes the
support of the boundary through Zariski-local étale coordinates.
[Kollár, arXiv:math/0508332v3, Theorem 36, p. 25](https://arxiv.org/abs/math/0508332v3)

`resolutionOfSingularities_of_kollar` takes this statement as a hypothesis.
The composite is proper because the finite-type starting scheme is
locally Noetherian. Its inverse image of the smooth locus is dense by
`IsStrictNormalCrossingsComplement.dense_range`. Together with the
isomorphism over the smooth locus, this gives the restriction and density
clauses for each smooth open in `ResolutionOfSingularitiesStatement`.
