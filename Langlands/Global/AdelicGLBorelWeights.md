# Diagonal weights and compact norm-one representatives for the adelic Borel

For the upper triangular Borel of \(\mathrm{GL}_r\) with indices \(i=0,\dots,r-1\), the coordinate of the half-sum of positive roots is \(\rho_i=(r-1-2i)/2\). The norm of the positive half of the adelic modulus character on a diagonal matrix with idele entries \(t_i\) is \(\prod_i |t_i|_{\mathbb A}^{\rho_i}\). The Lean proof identifies the scalar \(1\times1\) Levi blocks, takes logarithms of the pairwise determinant factors, and counts the indices above and below each diagonal entry.

The lemma `sum_positiveRoots` gives the finite sum identity
\(\sum_{i<j}(x_i-x_j)=\sum_i 2\rho_i x_i\) used in this calculation.

For every positive integer \(n\), there is a compact set of idele remainders for the decomposition \(x=a s^n q\), where \(a\) is rational, \(q\) belongs to that compact set, and \(s^n\) has the same idele norm as \(x\). The positive real section of the idele norm lifts the positive \(n\)-th root of \(|x|_{\mathbb A}\) to \(s\). The norm-one idele class representatives then give \(a\) and \(q\).

The diagonal modulus and removal of the \(n\)-th power coordinates apply to the inducing law in [Kazhdan and Patterson, *Metaplectic forms*, §II.1, pp. 107–109](https://www.numdam.org/article/PMIHES_1984__59__35_0.pdf).
