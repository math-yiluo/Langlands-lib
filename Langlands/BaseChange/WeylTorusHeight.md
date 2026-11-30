# Height of maximal torus points in their matrix conjugacy classes

For a nonarchimedean local field \(F\) and a rational maximal torus \(T\) of
\(\mathrm{GL}_n(F)\), `WeylTorus.exists_matrixHeight_le_conjugates` proves
`WeylTorusHeightStatement`. There is a nonnegative constant \(C_T\) such that
\(\sigma(t) \le C_T + \sigma(x^{-1}tx)\) for every \(t \in T(F)\) and every
\(x \in \mathrm{GL}_n(F)\). Here `matrixHeight` is the logarithm of the maximum
residue-normalized absolute value of the entries of a matrix and its inverse.

Choose a regular semisimple element whose centralizer in \(\mathrm{GL}_n(F)\)
is \(T(F)\). Its characteristic polynomial is separable.
Over its finite splitting field, conjugate it to a diagonal matrix with
distinct entries. Every torus element and its inverse commute with this
matrix in the chosen frame, so both are diagonal in that same frame. For any
conjugate of a diagonal matrix, the eigenvector equation and the ultrametric
sup norm bound on matrix-vector multiplication bound the absolute value of
each diagonal entry by the largest entry norm of the conjugate. Submultiplicativity
then controls the norm in the original frame by the norm of any conjugate and
a constant depending only on the fixed diagonalization.

The spectral absolute value of the splitting field restricts to the norm on
\(F\). Choose a scalar in \(F\) whose norm dominates the diagonalization
constant. Comparison with a largest entry of the conjugate gives a valuation
inequality on \(F\) itself, so the residue-normalized absolute value also
preserves it. Apply this to the matrix and its inverse and take logarithms.
The height is zero in rank zero.

The logarithmic matrix height is Waldspurger's *La formule de Plancherel pour
les groupes p-adiques* (2003), I.1, printed p. 242 (PDF p. 8). The height inequality
is the elementary spectral comparison for that height. It lets an extra inverse
power of one plus the height pass from the conjugate to the torus parameter in a
positive orbital integral.
