# Compact gradings for the real block parabolics

`blockRealCompactGrading` constructs the compact generator for the paired matrix coordinates used in the real parabolic calculation of Mœglin–Waldspurger I.7. An integer grading negated by the pairing permutation gives a diagonal matrix with entries \(-i e_j\). It is fixed by the paired real structure and by the paired Cartan operation. Conjugating back therefore realizes it as a real skew-symmetric matrix. Multiplication by \(i\) gives the desired grade matrix in the paired coordinates.

The eigenvalue of the adjoint action on the matrix unit at \((i,j)\) is \(e_i-e_j\). The matrix-unit decomposition spans the full algebra by these eigenspaces. The zero space consists of block diagonal matrices, the nonnegative spaces sum to the upper block parabolic, and the positive spaces sum to its strictly upper block part. These identities give the grading and the nilradical in the matrix basis.
