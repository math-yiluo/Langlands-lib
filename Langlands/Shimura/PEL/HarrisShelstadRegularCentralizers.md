# Centralizer volumes on the regular elliptic locus

The real group in the Harris signature charts has one factor of signature
`(n − 1, 1)` and definite factors at the other real places. In a
signature-orthonormal eigenframe of a regular semisimple point, its slice
centralizer has diagonal unitary matrices in every factor. In particular,
each centralizer element has multiplier one.

The characteristic polynomial lists the diagonal eigenvalues with
multiplicity, so regularity makes the eigenvalue list injective. The
entrywise commutation equations then force each off-diagonal entry of a
centralizer element in the eigenframe to vanish. The diagonal Gram matrix
of signs makes the signature adjoint act on diagonal entries by complex
conjugation. The similitude equation therefore identifies the real
multiplier with the squared complex norm of every diagonal entry. The
norm-one slice condition and nonnegativity force the multiplier to be one.

The theorem `harrisRegularEllipticCentralizerVolumeByEigenframes` proves
`HarrisRegularEllipticCentralizerVolumeStatement`. For each representative
of a regular elliptic stable class, the real slice centralizer and the
prescribed definite centralizer have equal total Haar mass at the common
positive trace-density scale of the measure package.

Stable conjugacy preserves the matrix characteristic polynomials and
spectral ellipticity. Normalization by a nonzero scalar preserves
distinctness of the roots, so the definite unitary point in the measure
package is also regular. For the representative and the definite
point, the eigenbasis theorem gives placewise eigenframes with diagonal
Gram matrices of signs. In both frames the group centralizer consists of
the diagonal matrices with entries of norm one, and the skew-adjoint
commutant consists of the diagonal matrices with purely imaginary entries.

Conjugation by the change of frames identifies the two matrix models.
The multiplier-one realization of the real centralizer and the definite
unitary realization make this a topological group isomorphism. The
same conjugation identifies the skew-adjoint commutants and preserves
the sum of the real parts of the product traces. The transported Haar
measure thus has the prescribed trace density on the definite
centralizer. Nondegeneracy of its trace form gives uniqueness at the
common scale, and taking total masses proves the equality.
