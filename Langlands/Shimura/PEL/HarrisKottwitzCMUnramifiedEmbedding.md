# Unramified local CM embeddings

`CMFrobeniusField.unramifiedEmbedding` constructs a `CMPlaceEmbedding` at
each place of the totally real field $E$ above a rational finite place with
a given `UnramifiedChart`. The CM Frobenius field $S$ has degree $n>0$ over
the CM center $K$. The result uses the field and the degree alone, independently
of the distinguished generator.

The global trace representation `unitaryTraceWittEmbedding` realizes $S$ in
$M_n(K)$, carrying complex conjugation to the maximal-Witt adjoint. The entry
formula for that adjoint follows by multiplying by the two antidiagonal Gram
matrices, as in `QuasiSplitReferencePair`. Extend the representation to the
rational completion. Flatness preserves injectivity. The matrix algebra and the
given algebra now have charts in the same product of completed matrix algebras,
so composing the first chart with the inverse of the second transports this
embedding to the desired target.

Both charts identify the same scalar matrices. Evaluating the chart involution
on a diagonal entry of a central element proves that the coefficient maps in
the chart extend the CM conjugation of $K$. Thus the entry formula gives the
required compatibility on $S$. The restriction construction of
`HarrisKottwitzCMAwayEmbedding` supplies the embedding with involution on each
completed factor over $E$.
