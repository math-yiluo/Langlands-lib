# Compactly supported majorants for a spherical Schwartz weight

For any finite list of Harish-Chandra Schwartz seminorms,
`exists_sphericalXiWeight_majorants` chooses a nonnegative exponent \(r\)
and a pointwise increasing sequence of nonnegative continuous functions
of compact support. Their complex-valued versions are Schwartz functions
with uniform bounds in the given seminorms. Their pointwise supremum
dominates \(\Xi(g)(1+\sigma(g))^{-r}\), where \(\sigma\) is the Cartan length.

The construction takes \(r\) at least as large as every exponent in the
list, cuts off the weight on increasing compact Cartan-length sublevels,
then smooths on both sides by a nonnegative bump near the identity. The
product estimate for Cartan length and the log modulus estimate for
\(\Xi\) compare the weight with its left and right translates by elements
of the bump support. The cutoff is eventually one on those translates
of each fixed point. The scaling by the bump mass and the weight
comparison constant then gives the lower bound for the supremum.

`ZeroGroupMixedSmoothing` moves a mixed invariant derivative of the
smoothed cutoff onto derivatives of the two kernels. Their support
stays in the original compact sets, and their \(L^1\) norms and the
translate estimate bound the derivative pointwise by a constant times
the spherical weight. Multiplication by the Schwartz seminorm weight
gives the uniform bound since the chosen exponent dominates the
seminorm exponent.
