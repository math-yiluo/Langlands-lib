# A determinant weight on the maximal compact subgroup

Let \(C\) be the opposite contracting subspace of the real ambient algebra.
The map defining `compactOppositeWeight` compresses left multiplication by the
inverse of a compact element to \(C\), then squares the determinant.

The trace orthogonality in `CoverOppositePeakAlgebra` makes the compression
an orthogonal projection following an isometry. The Pythagorean identity
expresses the squared norm lost under compression as the squared norm of
the residual in the convergent subalgebra.

For a contraction \(T\), the determinant square is the product of the
eigenvalues of \(T^*T\). Testing on an orthonormal eigenbasis puts every
eigenvalue in \([0,1]\). The product equals one exactly when every
eigenvalue equals one, which is equivalent to preservation of norms.
For the compression this forces the residual to vanish on the image of
\(C\). Thus the weight takes values in \([0,1]\) and attains one precisely
when left multiplication by the compact inverse preserves \(C\). Pairing
against \(C\) and its complement shows that this occurs exactly when the
compact element lies in the convergent subalgebra. On an opposite
factorization the opposite displacement then belongs to both summands,
so it is zero.

The weight is continuous by continuity of the determinant, and
right-invariant under the compact elements of the convergent subalgebra.
The latter property follows from multiplicativity of the compression
when the left factor belongs to that subalgebra.

This weight supplies the compact localization used in the method of
Bernstein and Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, §12. It uses the ambient algebra and the parabolic contraction
in place of matrix coefficients of a specified representation of a cover.
