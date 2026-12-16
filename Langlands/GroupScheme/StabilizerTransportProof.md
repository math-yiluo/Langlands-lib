# Transport by conjugation for a scheme action

`Langlands.GroupScheme.ActionStabilizer.fibreTransport` proves
`FibreTransportStatement`. The argument applies to the action on the Lie
algebra in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.1,
pp. 29–30. It isolates the step that makes conjugation independent of
choices on the locus of commutative centralizers.

The universal stabilizer is cut out by pulling back the diagonal of the
action space along the pair consisting of the action and the projection.
Separatedness makes this a closed immersion, and the same holds after any
base change. For a family of points $x$ over $T$, the range of the fibre
inclusion on a test scheme $U$ over $T$ therefore describes a subgroup of
the ambient group over $U$. `mem_range_fibreInclusion_iff` computes this
range by the base change formula for subgroup ranges, the comparison of
points over the two bases and naturality of the action. Its condition is
exactly that the element fix the restriction of $x$ to $U$.

If $gx=y$, the action law now identifies the conjugate by $g$ of this
subgroup with the subgroup fixing $y$ on every test scheme. The equality
of subgroup functors yields an isomorphism of the closed subgroup schemes
over conjugation. Monicity of the target inclusion gives uniqueness.
`IsTransport.trans` also records compatibility with composition, by
multiplicativity of inner automorphisms.

If $g'x=y$ as well, then $g^{-1}g'$ fixes $x$. When the source stabilizer
is commutative, this element centralizes every point of the stabilizer
after every restriction. Consequently its inner automorphism fixes the
inclusion of the stabilizer. Factoring $g'$ as $g(g^{-1}g')$ shows that
the same isomorphism lies over conjugation by $g'$.
