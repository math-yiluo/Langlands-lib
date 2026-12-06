# Restriction to the compact picture for archimedean block induction

The upper triangular times unitary factorization of an invertible matrix
places the triangular factor in the standard block parabolic. The parabolic
decomposition then writes that factor as a unipotent element times a block
diagonal element. For an induced section the left unipotent element drops
out, and its value is recovered from the compact slice by multiplying by the
nonzero inducing character at the diagonal factor.

This recovery proves injectivity and gives `compactRestrictionEquivRange`,
the linear equivalence onto the range of compact restriction. For a
meromorphic presentation, the formula for the numerator on the compact
picture gives the restriction of the value after division by the scalar
denominator.

The recovery is derived from the function realization of block induction in
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic` and the
triangular factorization in `Langlands.LinearAlgebra.TriangularUnitary`.
The underlying parabolic induction and compact picture are described by
J. Arthur, *Intertwining operators and residues I. Weighted characters*,
J. Funct. Anal. 84 (1989), §1, printed pp. 25–26.
