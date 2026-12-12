# Conjugacy of orthogonal adjoint projections

Let `h` be a nondegenerate Hermitian form over a field in which `2` is invertible.
Consider two idempotents `p` and `q` with `pq = qp = 0`, adjoint to one another for
`h`. Their images are totally isotropic. The orthogonal of the first image is
the kernel of `q`, so the second image complements that orthogonal. The
rank–nullity identity and the orthogonal dimension formula give equal
dimensions for the two images.

The sum of the two images is nondegenerate, with a standard hyperbolic basis
whose two halves span the respective images. For another pair with the same
image dimension, the corresponding standard bases give an isometry between the
two sums. Witt’s extension theorem, in the form
`EpsilonHermitianForm.exists_isometry_of_isometryEquiv`, extends it to the ambient
space. The extension sends the images of both projections to the corresponding
images. Taking the orthogonal of the second image identifies the kernels of the
first projections, so the extension intertwines the first projections as
endomorphisms. Preservation of the form and nondegeneracy then give the
intertwining identity for their adjoints.
