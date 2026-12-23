# Recovering the ordinary discrete trace by cutoff

`kpOrdinaryWordCell` proves `KPOrdinaryWordCellStatement`. Let $B$ be the
ordinary restricted action and let $A=W_l B$ include the outside word.
Write $M$ for its nonzero moment scale and $c$ for the split scale. The
proof assumes trace class of the discrete compression of $B$ and the
measure and topology hypotheses of the statement, including finite
volume of the norm-one quotient.

`kpOrdinaryWordConvolution` identifies $A$ with $M$ times the ordinary
integrated action of the inserted test. This test is continuous with
compact support after undoing the adelic coordinate change. The action
commutes with the discrete projection $P$. The split integral formula
`kpJointLinearOperator.apply` and its canonical normalization give the
norm-one action $J=M^{-1}cA$ with the split average taken once. The
intertwining formula for `kpTraceLinearUnitary` then identifies the
transport of $J$ with quotient convolution.

`discrete_word_traceClass` gives trace class of the discrete compression
of $A$. To pass from the compression to $JP$, `trace_extension` uses
trace cyclicity with the subspace inclusion and orthogonal projection.
Their composite on the subspace is the identity. Commutation identifies
the extension back to the whole space with $JP$, whose trace is therefore
$M^{-1}c$ times the trace of the discrete compression of $A$.

Split the quotient convolution into the transports of $JP$ and
$J(1-P)$. For compact measurable windows whose omitted volume tends to
zero, `kpQuotientConvolution.cutoff` gives the trace of the first part
as the limit of the kernel diagonal integral minus the cell diagonal
integral of the second part. Unitary transport preserves the trace.
Multiplication by $Mz$ supplies the period normalization and leaves $zc$
times the discrete trace. This argument uses no spherical factorization
at infinity and leaves the continuous cell integral explicit.
