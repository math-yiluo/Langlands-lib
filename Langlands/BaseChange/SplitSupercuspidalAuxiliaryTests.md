# Matched auxiliary tests for a split supercuspidal factor

The ordinary supercuspidal cutoff produces a compactly supported
cusp form with trace one on the given irreducible representation.
The scalar action of the centre needed for the cutoff follows from
admissible Schur's lemma. `splitMatchingUnitPadding` puts that test in
the first coordinate of a matching split tensor, leaving its ordered
convolution equal to the original test. `splitTensorCuspForm` supplies
the actual tensor test and its vanishing constant terms.

For a lower field of characteristic zero, apply
`TwistedSupercuspidalEllipticNonvanishingStatement` to its identity automorphism.
The intertwiner is the identity, and norm association in degree one is
ordinary conjugacy. This gives an elliptically supported lower test
with nonzero ordinary trace. Unit padding again gives concordance and
preserves elliptic support on the upper side.

The result retains the factor array, the pointwise tensor equation,
the convolution equality, and both support implications. These are
the local data used at the cuspidal and elliptic auxiliary places in
Arthur–Clozel, Chapter 1, §6.3, printed p. 56. The lower trace values are
for the exact Haar measure that defines the matching convolution.
