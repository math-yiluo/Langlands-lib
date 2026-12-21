# Ordinary terminal models of products in the mixed comparison

The two half-shifts in the standard module of AGIKMS, Proposition 4.5.2,
printed pp. 94–95, need not be individually self-dual. `DualAt D A X i`
records finite length of \(A\) and the existence of an ordinary equivariant
isomorphism from the quotient of its degree \(i\) term by the incoming
image to \(X\). `SupportAt D A i` means that \(A\) is a subquotient of
normalized induction of a finite-length quasicuspidal representation on a
Levi with \(i+1\) blocks, for positive ambient rank. Neither predicate
requires a twisted operator.

For a standard quotient at positive rank, `SupportAt.standard` composes
the cuspidal quotient map of the segment-head product with the given
surjection. The cuspidal tensor is irreducible and quasicuspidal. Its
shape has length equal to the cardinality of the cuspidal content,
which is positive by the rank hypothesis.

`DualAt.product` is conditional on `TerminalProductStatement`, the
ordinary opposite-induction isomorphism corresponding to AGIKMS
Theorem B.2.3(5), p. 159. If \(X,Y\) model the quotients of \(A,B\)
at their respective support degrees \(i,j\), it identifies the quotient
for \(A\times B\) at \(i+j+1\) with \(Y\times X\). The proof applies
the binary induction functor to the two model isomorphisms in reverse
order. Transporting the rank of the source from \(a+b\) to \(b+a\)
leaves the desired product on the target without a rank cast.
`DualAt.standardProduct` derives the degree for the sum of the two
multisegments by adding the positive cardinalities and subtracting one.
`DualAt.rankCast` and `DualAt.equiv` allow changes of total rank and
target model, respectively.
