# Compact descent of unitary Lie orbital integrals

`exists_unitaryLieCentralizerDescent` transfers the ambient Lie orbital
integral at a nearby regular angle to an integral over the centralizer of
the reference torus point. It gives one smooth compactly supported matrix
test for the neighborhood. The reference angles satisfy the condition
that equality of circular eigenvalues within a factor implies equality
of the angles. Under this condition the centralizer fixes the reference
imaginary diagonal.

The exponential intertwines matrix conjugation and sends imaginary
diagonals to the torus. Thus the image of the compact support of the
matrix test under the exponential gives a compact set of group
matrices. Compactness of the conjugators modulo the reference centralizer
for nearby separated clusters then gives a compact set in the quotient.
The quotient normalization of a compact weight gives fiber integral one
on this set.

`unitaryLieCompactConjugationAverage` averages the test against this
weight. Differentiation under compact parameter integration gives
smoothness, and the conjugates of the support by the inverse elements
in the weight's support lie in a compact set. For each regular angle the
orbital integrand has compact support in the conjugator. The product
integrand in the two Haar variables therefore has compact support.
Fubini's theorem and left translation in the ambient group reduce the
iterated integral to the original orbital integral, using the
normalized fiber integral. Translation by the fixed imaginary diagonal
gives the test for the centralizer Lie integral in angle differences.

`exists_unitaryBlockLieCentralizerDescent` transfers the same identity
through the block centralizer isomorphism. It works with any
bi-invariant Haar measure on the block group. Restriction along the
closed block diagonal embedding yields the test on the block
matrix algebra.
