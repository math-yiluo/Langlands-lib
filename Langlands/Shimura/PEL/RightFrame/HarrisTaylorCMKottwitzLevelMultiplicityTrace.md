# The multiplicity trace at a finite level

`levelFixedMultiplicityCompression` compresses a bounded quotient operator
to the level-fixed real multiplicity subspace. For the trace comparison,
take a compact rational left quotient with quotient measure compatible
with ambient Haar measure and counting measure on the discrete rational
subgroup. The ambient measure is the pushforward of product Haar measure
in the real norm-one and finite-adelic coordinates. Its finite factor
gives the compact open level \(J\) volume one.

Choose a unit vector in a complete irreducible real subrepresentation.
Evaluating the bounded real intertwiners from that subrepresentation into
a closed finite-translation-invariant subspace at this vector gives the
multiplicity space. The finite test includes the central character
correction from `compactFiniteTest`.
`multiplicityTrace_eq_trace_levelFixed` identifies the operator trace
on the full real multiplicity space with the linear trace on its
\(J\)-fixed vectors.

The integrated finite test preserves the real multiplicity space because
finite translations preserve the ambient summand and commute with the real
action. Left invariance of the test under the level gives level-fixed output.
`multiplicitySpace_inf_levelFixed` identifies the fixed subspace with the
multiplicity space of the level-fixed ambient subspace, and
`finiteDimensional_levelFixedMultiplicitySpace` establishes its finite
dimension. The compression factors through that subspace. Cyclicity of the
trace reverses the order of the factorization. An orthonormal basis computes
the same diagonal sum for the operator trace and the linear trace.
