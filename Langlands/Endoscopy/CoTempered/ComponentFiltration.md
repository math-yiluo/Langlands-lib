# Fixed graded pieces in the component trace

The single-piece case of AGIKMS, Appendix B, Proposition B.3.2(2a),
motivates a geometric expansion of the twisted traces in the terminal
complex of §§B.4–B.5. This module gives a sufficient condition for that
expansion in terms of filtrations of representations. It is an internal
deduction using `BaseChange.twistedDistributionFiltrationAdditivity`.

## Quotients of a preserved filtration

A `Piece` bundles an admissible representation and a linear operator.
Its `trace` is the twisted distribution of this operator. An
`OrbitFiltration` of a representation \(R\) with operator \(T\) consists
of a finite filtration by subrepresentations preserved by \(T\), with
the following data on the successive quotients.

* An injection from the labels of the fixed pieces identifies distinct
  quotients. Each such quotient is equivalent to the corresponding
  model, by an intertwiner carrying its induced operator to the given
  operator.
* Each remaining quotient is `Exchanged`. It has an equivariant
  projection \(P\) with \(P T_i=T_i(1-P)\), where \(T_i\) is the induced
  operator. The complementary idempotents \(P,1-P\) have sum one, and
  each diagonal block of \(T_i\) is zero.

`Exchanged.vanish` applies the off-diagonal trace formula to those two
idempotents. `OrbitFiltration.trace` first adds the traces on all actual
successive quotients, then discards the exchanged ones and transports
the others by the specified equivalences. This proves equality of
distributions for admissible \(R\) without a splitting of the filtration.

## Stable terms of the complex

`FilteredTerms` uses the natural transport before the orientation sign
on each stable term. The fixed pieces are indexed by minimal double
coset representatives \(w\) in the folded Coxeter system. The model for
each such piece depends only on \(w\) and the intersection of the
transported simple roots with the retained Levi roots. Requiring the
same models across different terms is what makes their traces suitable
for the weighted Weyl sum.

`LongestTransfer` asks that each ambient test function admit a common
Levi test supported off the identity component. The longest pieces
must give the corresponding stable Levi term traces, and the assigned
Levi character must give the target induced twisted trace.
`geometricTerms_of_filtered` takes the trace of each model as the weight
in `GeometricTerms`, using `OrbitFiltration.trace` and reindexing a sum
over the subtype of minimal representatives. It requires the indicated
filtrations and transfer as hypotheses. Constructing them from parabolic
geometry is a separate issue.
