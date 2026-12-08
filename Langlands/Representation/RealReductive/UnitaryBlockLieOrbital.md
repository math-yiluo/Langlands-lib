# Centralizer orbital integrals in unitary block coordinates

`unitaryBlockAngleEquiv` reindexes angles by the increasing enumeration of
each eigenvalue fiber. The original imaginary diagonal is the embedding of
the imaginary diagonals of the blocks. `unitaryBlockLieOrbitalIntegral`
integrates on the product unitary group of these blocks.

`unitaryCentralizerLieAngleIntegral_eq_blockLieOrbitalIntegral` changes
variables by the topological group equivalence from the block group to
the centralizer. Block embedding preserves multiplication and the
imaginary diagonal, so the integrand becomes the restriction of the
original matrix test to the block diagonal algebra. This algebra embeds as
a closed subspace. Restriction therefore preserves compact support, and
the embedding is linear, so smoothness and the value at zero are preserved.

`exists_unitaryBlockLieOrbitalDescent` combines exponential descent to
the reference centralizer with this change of variables. It gives the
ambient group integral on nearby regular angles using a single compactly
supported smooth block test. The pulled-back Haar measure has the given
trace density because block embedding expresses the trace form as the sum
of the block trace forms. The value of the test at zero is the specified
quotient orbital integral at the reference point.
