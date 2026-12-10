# Last-row coordinates on the compact unitary Lie algebra

In the split \(\mathbb C^{m+1}=\mathbb C^m\oplus\mathbb C\), a skew-Hermitian
matrix has the unique form
\[
\begin{pmatrix} A&-z^*\\ z&\mathrm{i}s\end{pmatrix}.
\]
Here \(A\) is skew-Hermitian, \(z\) is a complex row and \(s\) is real.
`unitaryLastRowLieCoordinates` is the real linear equivalence given by this
formula.

Multiplying block matrices and taking the real trace gives
\(\operatorname{Re}\operatorname{tr}(AA')-
2\sum_j\operatorname{Re}(z_j\overline{w_j})-st\).
In particular the upper-left block is orthogonal to the last-row
directions for the trace form. Using the real and imaginary matrix units
and the single diagonal parameter, the horizontal Gram matrix has \(2m\)
entries \(-2\) and one entry \(-1\) on its diagonal. The square root of the
absolute determinant of the full Gram matrix is therefore \(2^m\) times
the corresponding quantity for the upper-left block.
