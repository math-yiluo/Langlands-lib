# Integrated traces on a finite-index normal subgroup

The pullback of a bi-invariant measure to a measurable normal subgroup is invariant under ambient conjugation. Conjugation is a left translation followed by a right translation, and its inverse image of the normal subgroup is the subgroup itself. The pushforward along the subgroup inclusion identifies the pulled-back measure with the ambient measure restricted to the subgroup.

`normalSubgroupCharacterSum` sums a subgroup character composed with conjugation by the inverse coset representatives. For a test supported in the normal subgroup, `conjugateCompressionAlong_integral` represents each compressed operator along a bounded retraction as the constituent operator of the conjugated test. Changing variables in each integral moves conjugation from the test to the constituent character. Then `integral_normalSubgroupCharacterSum_eq_traceSum` identifies the integral against the character sum with the sum of compressed traces.

For an irreducible unitary representation with a nonzero closed invariant subspace for the finite-index normal subgroup, `exists_sum_conjugateCompression_trace_eq_smul` supplies a scalar independent of the test. The orthogonal retraction gives the integrated comparison `exists_integral_sum_conjugates_eq_smul_trace`.
