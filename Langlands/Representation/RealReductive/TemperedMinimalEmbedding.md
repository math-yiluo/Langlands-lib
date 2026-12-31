# Tempered embeddings with prescribed minimal pair and abelian zero Levi

`temperedCharacterEmbedding` specializes the standard face construction
of `temperedDiscreteSeriesEmbeddingAt`. Assume the group has inner type,
every cuspidal pair is minimal, and the chosen minimal pair $B$ has
abelian zero Levi $M$. Then any irreducible unitary tempered Hilbert
representation embeds isometrically and equivariantly in the normalized
induction for $B$ of a unitary character of $M$ and a purely imaginary
split parameter. This conclusion asserts an embedding. Surjectivity
also follows if the induced representation is irreducible.

Start the discrete series construction with the pair opposite to $B$.
It gives a standard face $P$ whose opposite is cuspidal. By minimality,
the inclusion of split components is equality. Every positive root for
the starting pair restricts to a positive root of the face, since the
other possibility is zero restriction and the inclusion is surjective.
Thus the negative of the regular element of $P$ is in the open chamber
of $B$. The positive eigenspace descriptions for this element identify
the nilradicals of the opposite of $P$ and $B$.
`normalizedInductionCongr` now transfers the embedding to $B$.

Schur's lemma for unitary representations makes the action of $M$
scalar. The scalars form a continuous character, of norm one by
compactness of $M$. A unit vector identifies the character space with
an invariant line, necessarily the entire coefficient representation.
`normalizedInductionCoeffEquiv` induces this isometry between compact
pictures. The closed range argument for an isometric intertwiner is
`HilbertRepresentation.surjective_of_isometry_intertwines`.

Finally `ParabolicPair.exists_unitary_leviCharacter` forms the character
of the full Levi given on $m\exp H$ by $\chi(m)\exp(\nu(H))$. The split
coordinate and the projection to $M$ in `ParabolicLanglands` are
continuous homomorphisms. Their values on the two factors give the
restriction formulas, and the vanishing real part of $\nu$ gives the
norm assertion.
