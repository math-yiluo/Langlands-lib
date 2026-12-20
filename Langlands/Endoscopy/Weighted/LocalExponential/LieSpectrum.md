# Reduction of Lie eigenvalues to a maximal torus

Adding a commuting nilpotent to a unit preserves invertibility. Apply this to a scalar matrix minus the semisimple part of a matrix, with the negative of the nilpotent part. By the characterization of characteristic roots by the spectrum, every root of the original matrix is a root of the semisimple part. Both nilpotence and commutation pass through the matrix equivalence with endomorphisms and through entrywise scalar extension.

For a rational Lie element use `semisimpleKernel` and its compatibility with the tangent matrix of every representation. Apply the common maximal torus theorem for commuting semisimple elements to the singleton list of this semisimple part. Restriction of the representation to this torus gives a rational tangent vector whose matrix still has the specified root.
