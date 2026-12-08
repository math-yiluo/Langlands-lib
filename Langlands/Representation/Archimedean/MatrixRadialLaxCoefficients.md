# Root coefficients for the matrix radial recursion

For pairwise distinct \(a_i\) in a field, let \(B_{ij}=a_i/(a_i-a_j)\) and \(C_{ij}=a_i a_j/(a_i-a_j)^2\) for \(i\ne j\), with zero diagonal entries. Let \(s_i=\sum_j C_{ij}\) and \(H=\operatorname{diag}(s_i)-C\). The derivations satisfy \(D_i(a_j)=\mathbf{1}_{i=j}a_j\).

`MatrixRadialLaxCoefficientStatement` gives \(BH-HB=\operatorname{diag}(D_i s_i)\). The proof expands the \((i,j)\) entry as the sum over \(\ell\) of
\[
C_{i\ell}(B_{\ell j}-B_{ij})+C_{\ell j}(B_{ij}-B_{i\ell}).
\]
For \(i\ne j\) the terms with \(\ell=i,j\) cancel, and the terms with three distinct indices are zero by clearing the pairwise differences. For \(i=j\) the summand is \(C_{i\ell}(B_{\ell i}-B_{i\ell})=D_i C_{i\ell}\), using \(B_{\ell i}+B_{i\ell}=1\) off the diagonal and \(C_{i\ell}=B_{i\ell}^2-B_{i\ell}\). The derivative formulas follow from the quotient and product rules for \(D_i\).
