# Bounding the commutant by conjugate blocks

Let $\pi$ be unitary and let its restriction to a normal subgroup $H$ be
a finite orthogonal sum of irreducible representations $\delta_a$.
For a finite set $s$ of ordered pairs of indices, `CoversConjugateBlocks`
asks that for each $a$ we can conjugate $\delta_a$ by some $g\in G$
so that all pairs $(b,c)$ with $\delta_b$ equivalent to the conjugate
and $\delta_c$ equivalent to $\delta_b$ lie in $s$. Thus it suffices to
keep one whole multiplicity block per orbit of restricted types.

`IsOrthogonalSumOf.commutant_le_of_conjugate_blocks` bounds the complex
dimension of the full commutant by $|s|$. This is the block argument of
`OrthogonalSumCommutant` combined with conjugation of the subgroup action.
It requires no index bound on $H$.

Write $j_b$ for the summand embeddings. For $T$ in the full commutant,
$j_c^*Tj_b$ is a bounded $H$-intertwiner. The unitary Schur lemma makes
one linear scalar test sufficient to determine this entry. Suppose all
tests for pairs in $s$ vanish. For a type whose block is retained, every
entry from that type vanishes since entries to inequivalent types vanish
automatically. Reconstructing vectors from the adjoint coordinates proves
that $T$ kills every copy of the retained type.

For an arbitrary $a$, choose $g$ as in the definition. The coordinates of
$\pi(g^{-1})j_a$ intertwine the conjugate action $h\mapsto\delta_a(ghg^{-1})$
with the respective summand actions. Thus only copies of the retained
type can have nonzero coordinates. Consequently $T$ kills this translated
image and, by commutation, the image of $j_a$. These images span the
space, proving injectivity of the scalar tests and the dimension bound.

If each orbit has a multiplicity-one representative, the diagonal entries
for the chosen representatives suffice. This gives
`commutant_le_of_conjugate_representatives`. In the single-orbit case the
representation is nonzero and the bound is one. Applying the commutant
criterion to the single identity embedding gives
`isIrreducible_of_transitive_restrict`.
