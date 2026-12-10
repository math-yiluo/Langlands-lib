# Tangent and trace pairing in boost coordinates

`hasFDerivAt_signatureBoostMatrix_zero` gives the real derivative
of \(B\mapsto P(B)\) at zero. Both diagonal blocks are smooth and even
in \(B\). Composing either with negation at zero gives the negative of
its derivative, so uniqueness forces that derivative to vanish. The
two off-diagonal derivatives are the identity and conjugate transpose.

`signatureBoostBlockTangent` assembles these cross directions and the
two diagonal directions. `re_trace_signatureBoostBlockTangent_mul`
splits the real trace of a product into the two diagonal trace pairings
and twice the Euclidean pairing on the complex entries of the
rectangular block. The proof multiplies the blocks and uses cyclicity
and conjugation of the trace to identify the two cross contributions.
