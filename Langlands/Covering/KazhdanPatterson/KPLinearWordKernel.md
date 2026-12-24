# Ordinary Hecke words on the norm-one quotient

Fix a number field, rank $r+1$, a finite set $V$ of finite places, and a
restricted test with smooth compact kernel at infinity. Each letter of a word
outside $V$ specifies a spherical Hecke operator or its adjoint.
`kpLinearWordKernel` inserts these letters in order into the adelic test by
`kpTraceInsertWord`, with spherical Haar measure at each insertion. Continuity
of the place maps follows by transport along the adelic matrix coordinates.
The regularity of the original test and the compact supports of the letters
then give a continuous compactly supported adelic function.

`kpLinearWordKernel.integral` applies the iterated integration identity
`wordIntegral` from `KPLabelConvolutionWordProof`. The integrated right action
of this function equals the ambient word applied after the restricted test.
This includes the empty word.

Choose a Haar measure $\alpha$ on the positive split centre. Write $s$ for
`kpTraceLinearSplitScale K r α 1` and $F$ for the `ordinarySplitAverage` of
the word kernel. In `kpLinearWordKernel.split`, changing variables to the
split and norm-one coordinates introduces the factor $s$ on the operator.
The action factors through the norm-one coordinate, so integration in the
split coordinate produces $F$. The intertwining formula for
`kpTraceLinearUnitary` then identifies this scaled operator with quotient
convolution by $F$ in `kpLinearWordKernel.convolution`.

Assume the ordinary period measure is finite and the additive adelic quotient
is compact. Given a label function and a real value, let $P$ project onto the
corresponding closed cuspidal sum. On each compact measurable cutoff integrate
the geometric diagonal of $F$ and subtract the integral of the cell diagonal
of the scaled operator with input projection $1-P$, transported by the same
unitary. Multiply this difference by `kpLinearNormalization K r`. As the
omitted volume tends to zero, `kpLinearRestrictedWordTrace.period_limit` gives
the limit $s$ times the labelled word trace. This follows by scaling
`kpLinearRestrictedWordTrace.projected` and applying `IsKPProjectedTrace.period_limit`.
The formula takes the limit of the difference and requires no separate
convergence of the two integrals.
