# Eigenvalues of convergent matrix powers

For a root of the characteristic polynomial after extension of scalars, choose a nonzero eigenvector. Entrywise continuity transports convergence of a sequence of matrix powers to convergence after extension, and then to convergence after application to the eigenvector. A nonzero coordinate detects the limit of the corresponding scalar powers.

If all powers tend to zero this gives eigenvalue norm strictly less than one. If the $p^m$-th powers tend to the identity, eventually a $p^m$-th power of the eigenvalue has distance less than one from one. `norm_sub_one_of_pow` in `Residue` gives the same strict bound for the eigenvalue itself. `root_add_one` converts a root for the matrix minus the identity to a root for the matrix by using the eigenvector equation.
