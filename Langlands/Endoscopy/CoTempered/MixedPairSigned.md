# Signed extensions on ordered pairs

This is a specialization of `Sequence.signedDual` and
`Sequence.signedWithInclusion` to the block models of `MixedNormalized`.
The choice of order comes from the dual induction in AGIKMS, Proposition
4.5.2 and Corollary 4.5.3 (arXiv:2410.13504v3, pp. 94–96).

`halfPair` puts the twists of a common base representation at exponents
$-1/2,1/2$, in that order. `signedSingle` constructs a nonsplit extension
on this middle representation with the chosen Arthur rows at the ends.
The signed operator acts there by the specified Arthur operators multiplied
by `MixedCross.sign lift R` on the subrepresentation and by $\beta$ on the
quotient.

`signedFamily` induces with an additional representation $P$ on the left
at zero exponents. Given an embedding of $Q$ into `halfPair`, it identifies
the inclusion of the new extension with `pairMap` of this embedding after
an isomorphism from the subrepresentation to $P\times Q$.
`pairMap_injective` checks the identity and the given embedding separately
and applies injectivity of the induced block map.

Both constructions require a twisted exact sequence with irreducible
ends, a standard middle representation and a two-way ordinary terminal
comparison for it, and the signed terminal comparisons for the ends.
The family also requires the ordinary terminal identification with
$P\times Q$. The sign and the choice of rows enter through these hypotheses.
The constructions alone do not evaluate the scalar $\beta$ or establish
normalization of the induced operator.
