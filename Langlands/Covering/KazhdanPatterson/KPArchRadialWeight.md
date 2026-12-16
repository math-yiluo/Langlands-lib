# A smooth transfer weight on invertible complex matrices

In `Langlands.KazhdanPatterson.KPArchRadial` let $T$ be a complex matrix of
size $k$ and write $A=T^{\mathsf t}(T^{\mathsf t})^*$ for `rowGram T`.
The Kronecker product gives a polynomial matrix `powerTensor` of size $k^2$,
\[
 B_n(A)=\sum_{i=0}^{n-1} A^i\otimes A^{n-1-i}.
\]
Define `powerQuotient` as the real part of
$\det B_n(A)/(n^k\det(A)^{n-1})$. The function `radialWeight` multiplies
its real square root by $n^{\binom{k}{2}}$. The formulas use total Lean
operations. The positivity and smoothness results assume $n>0$ and $T$
invertible.

`HasSingularSquares.radialWeight_eq` identifies this weight with
`triangularWeight n x` for any positive tuple $x$ giving a unitary
diagonalization of $A$ and any $n>0$. The tuple can have repeated entries.
`radialWeight_pos` gives strict positivity. `contDiffAt_radialWeight`
establishes real smoothness for any parametrization by a real normed space
with entries smooth at the point in question.

The construction expresses the divided differences in `KPArchPowerJacobian`
in terms of the matrix itself. Conjugation by $U$ on $A$ gives conjugation
by $U\otimes U$ on $B_n(A)$ for unitary $U$. For a diagonal $A$ with
entries $x_i$ the tensor matrix is diagonal with entries
$Q_n(x_i,x_j)=\sum_{m<n}x_i^m x_j^{n-1-m}$. `prod_powerDiff` separates
the two orders of each off-diagonal pair using symmetry and extracts the
diagonal factors $n x_i^{n-1}$. Thus
\[
 \det B_n(A)=\mathrm{powerWeight}(n,x)^2 n^k\det(A)^{n-1}.
\]
For invertible $T$, positive definiteness supplies a positive spectrum.
The denominator is nonzero and the quotient is strictly positive. Entrywise
smoothness of the Gram matrix, powers, Kronecker sum and determinant now
allows division and the smooth square root at that point.
