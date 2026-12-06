# Compact-uniform absolute convergence of the Kazhdan–Patterson series

The theorem `kpEisensteinAbsoluteConvergence` proves the compact-uniform
absolute convergence proposition in `KPEisensteinConvergenceStatement`.
It applies to the inducing sections of \(\mathcal F_0(\omega)\) with
real parameter \(\lambda\) satisfying \(\lambda_i-\lambda_{i+1}>1\)
for each adjacent pair. This is the chamber used in the Eisenstein
construction of Kazhdan and Patterson. [*Metaplectic forms*, §II.1, pp. 107–109](https://www.numdam.org/article/PMIHES_1984__59__35_0.pdf)

The section estimate bounds the norm of the induced function by a
constant times the linear Iwasawa weight of exponent \(\lambda+\rho\),
evaluated at its projection to the adelic matrix group. The projection
maps a compact subset of the cover to a compact subset of that group.
Right multiplication by any element of the projected compact set
increases the weight by at most a fixed factor. For the lift of a
rational coset representative, the projection is the usual rational
matrix in the adelic group. Thus one fixed multiple of the spherical
weight on the rational cosets bounds every summand on the compact
set. The theorem `adelicBorelWeight_summable` proves summability of
this majorant in the given chamber.
