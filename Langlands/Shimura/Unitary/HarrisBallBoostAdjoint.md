# The adjoint action of a Harris boost in Witt coordinates

The boost is the exponential of the real split generator. Its distinguished
matrix in the Witt basis is `harrisBallWittDiagonal`. The diagonal entries
are \(\exp(t w_i)\) for the split weights \(w_i\) on the indices
\(0, \dots, r+1\) of `Fin (r + 2)`: \(w_0 = 1\) at the first index,
\(w_{r+1} = -1\) at the last index, and \(w_i = 0\) at every remaining index.
So the diagonal entries are \(e^{t}\), \(e^{-t}\), and \(1\) at these
positions. When \(r = 0\) there is no remaining index, and the matrix is
\(\operatorname{diag}(e^{t}, e^{-t})\).

The inverse boost has parameter \(-t\) by the one-parameter group law.
Conjugating a distinguished Witt matrix unit \(E_{ij}\) by the boost
multiplies it by \(\exp(t(w_i-w_j))\), since left and right multiplication
use its row and column diagonal entries. The other entries in the family
remain zero. In particular the inverse boost acts on each positive Witt
matrix unit by a real exponential of strictly negative degree in \(t\).
