# Finite-index sums of traces along bounded projections

`conjugateCompressionTraceSum` sums the traces of the conjugate compressions of
an ambient operator along the chosen coset representatives.
`conjugateCompressionTraceSum_eq_mul` computes the sum for a trace-class
operator when the inclusion composed with the retraction commutes with the
subgroup and its sum of conjugates is scalar.

The proof uses trace cyclicity in `conjugateCompressionAlong_trace` to put
each trace on the ambient space. The trace-class ideal property allows
finite trace additivity, so the resulting single trace contains the scalar
conjugate sum. Trace linearity pulls that scalar out.

For a finite internal sum of closed invariant subspaces in a representation
with scalar commutant, `exists_nonzero_smul_of_internalSum` supplies a
coordinate projection with a nonzero scalar conjugate sum. This yields
`exists_internalSum_conjugateCompressionTraceSum_eq_mul` with the same
summand and scalar for all choices of test operator and coset representatives.
The bounded coordinate projections come from the inverse of addition on
the internal sum.
