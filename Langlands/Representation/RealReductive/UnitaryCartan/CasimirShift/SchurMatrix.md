# The trace Casimir on matrix Jacobi–Trudi functions

The polynomial in the first \(n\) power traces supplied by `CharacterPowerSum` gives the smooth function `factorJacobiTrudi` of one matrix factor for every integral weight \(\alpha\). For \(\alpha(a)\geq 0\) at each index \(a\), the quadratic operator acts on this function by the eigenvalue `weightCasimir α` at every ambient matrix. The smooth polynomial chain rule has the same power-trace drift and derivative products as the radial power-sum chain rule. The proof evaluates the latter at the characteristic roots, counted with multiplicity.

For a nonnegative weight \(\alpha\), write \(F_i\) for the corresponding `factorJacobiTrudi`. Let \(H\) be smooth and fix a matrix tuple \(M\), a factor \(j\), and a complex scalar \(c\). If \(D_X H(M)=c\operatorname{tr}(X_j)H(M)\) for every real unitary Lie direction \(X\), then `derivativePair` applied to \(F_i,H\) at \(M\) is
\[
\delta_{ij}\,c\left(\sum_a\alpha(a)\right)F_i(M)H(M).
\]
The contraction of the derivative of a power trace \(P_k\) with the trace of the tangent direction in the same factor is \(k P_k\), and the contraction across distinct factors vanishes. The first-derivative polynomial chain rule therefore identifies the same-factor contraction with Euler differentiation on the power-sum expression. These identities follow from the matrix-unit contractions in `TracePower` and `TraceSymbol` and their algebraic counterparts in `SchurRadial`.
