# Trace of a tensor endomorphism composed with a cyclic shift

`Langlands.cyclicTensorTrace` proves `Langlands.CyclicTensorTraceStatement`.
Let \(T_0,\ldots,T_m\) be endomorphisms of one finite-dimensional vector
space over a field. On the tensor power of that space, compose the
tensor of the \(T_i\) with the linear map
\(v_0\otimes\cdots\otimes v_m\mapsto v_1\otimes\cdots\otimes v_m\otimes v_0\),
applying the shift first. Its trace is the trace of \(T_0\cdots T_m\).

The proof uses a tensor basis made from the same basis in each
coordinate. The diagonal coefficient indexed by a tuple is the
product of the matrix entries whose two indices are consecutive in
the tuple, with the final index paired with the first. The sum of
these coefficients is the trace of the matrix product. To verify that
sum, the proof expands an entry of the product by induction, using
the equivalence between a tuple and its head and tail. On diagonal
entries the final column equals the first row, which yields precisely
the cyclic index formula.

`Langlands.FiniteRankEnd.trace_factorized_cyclicTensor` handles a
common finite-dimensional factorization of endomorphisms on a larger
complex vector space. The common map back into that space commutes
with the shift after taking its tensor power. The trace of the
factorization therefore reduces to the cyclic trace identity on the
finite-dimensional carrier.

This linear-algebra identity accounts for the trace contraction in
the split cyclic tensor model used for local base change.
