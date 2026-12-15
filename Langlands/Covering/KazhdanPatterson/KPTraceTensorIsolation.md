# Isolation on the fixed-centre fibre

`KPTraceCoverData.CompressionSum` records a `HasSum` of compression traces
on an indexed family of subspaces with a common scalar multiplier.
If the value is nonzero, `CompressionSum.exists_ne_zero` gives an index
with nonzero compression trace by uniqueness of the sum.

`tensorCentralIsolation` applies to a `kpTraceTensorOperator` with the
`TameFixed` property. The finite places outside $V$ must be tame and must
lie outside the set of places excluded in `TameFixed`. It assumes an
orthogonal decomposition of the discrete part into irreducible subspaces,
a linear operator fixed outside $V$ with trace-class cuspidal compression,
and the trace identities for all ordered Hecke words with a common
multiplier $q$.

The trace class, discrete image and genuineness clauses of the tensor
operator together with `TameFixed` supply the hypotheses of
`tameWordIsolation`. This gives a sum over the Satake fibre for the selected
linear index. Since the image also lies in the specified central eigenspace,
`kpDiscreteTraceWeight_hasSum_central` restricts this sum to indices with
that central character. The resulting sum equals the selected linear
weight. Its index is the one used by `globalLift_on_tameFiber`, independent
of the operators in the word identities.
