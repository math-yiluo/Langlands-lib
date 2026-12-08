# Definite collision blocks and their centralizer mass

`HasDefiniteCollisionBlocks` says that coordinates with the same circle
eigenvalue have the same signature in each factor. It is equivalent to
vanishing of the noncompact collision count. Every permutation fixing the
spectrum then preserves the signature, so the Weyl ratio is one.

A matrix commuting with the reference diagonal matrix has entries only within
the eigenspace blocks. With definite collision blocks, the two signature signs
in the adjoint of each such entry cancel. The original and definite adjoints
therefore agree on the diagonal commutant. This gives
`definiteCentralizerEquiv` on the same underlying matrices and an equality of
the corresponding skew commutants. Compactness follows from the definite
unitary group, whose matrices form a closed set with bounded entries.

The Library nondegeneracy theorem for the product trace pairing on a
semisimple unitary skew commutant applies to the diagonal torus point.
Haar uniqueness expresses one measure as a scalar multiple of the other.
Their exponential-box limits in a basis with nonzero Gram determinant force
the scalar to be one when the two trace densities agree. The group equivalence
preserves the matrices in each box, so the specified real and compact-form
centralizer measures have equal total mass in the definite-block case.
