# A supercuspidal embedding on one factor

`AubertLevi.cuspidal_embedding_prod` concerns an admissible complex representation $W$
of $\mathrm{GL}_n(E)\times H$ for a nonarchimedean local field $E$ and $n>0$. An irreducible
supercuspidal subquotient of its restriction to the first factor embeds in that
restriction. The result is internal to the calculation of supercuspidal support
in a Levi induction-Jacquet term.

For an open subgroup $K$ of $H$, `slice W K` is the space fixed by $1\times K$.
The first factor preserves this space by commutativity of the two actions. It
acts smoothly by restriction of open stabilizers. In `slice_admissible`,
the $L$-fixed vectors in the slice inject into the
$L\times K$-fixed vectors of $W$ for every open $L$ of the first factor.
Admissibility of $W$ therefore bounds their dimension.

Given a subrepresentation of the restriction surjecting onto the irreducible
representation, lift one nonzero vector. Smoothness gives an open $K$ fixing
the lift. Intersecting the subrepresentation with the slice still gives a
nonzero map to the irreducible representation, hence a surjection. This proves
`exists_slice` without requiring admissibility of the entire restriction.

For the resulting admissible GL representation, `cuspidal_embedding` pulls
both representations back along the continuous isomorphism from the Levi
with the single block of size $n$. The quotient map remains surjective and
`AllField.CuspidalSupport.singleBlockCuspidalityClause` identifies the
pullback of the supercuspidal representation as cuspidal. Apply the embedding
conclusion of `AllFieldBZ.CuspidalSupport.leviCuspidalConstituentTheorem`.
Surjectivity of the one-block isomorphism makes the resulting injection
GL-equivariant. Including the slice in $W$ finishes the proof.
