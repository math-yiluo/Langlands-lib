# The polar factor after adjoining one real row

`realExtendRow` adjoins a first row \((t,v)\) to a square matrix,
with zeros in the first column below \(t\). Consider
\[
 H=\begin{pmatrix}t & v\\0&\operatorname{diag}(x)\end{pmatrix},
 \qquad HR=L\operatorname{diag}(u),\qquad
 H^{\mathsf T}L=R\operatorname{diag}(u).
\]
Here \(x,u\) are positive lists of lengths \(k,k+1\) with disjoint
sets of values, \(x\) has distinct entries, \(\prod_j u_j=t\prod_i x_i\),
and \(L^{\mathsf T}L=1\). For singular frames \(L,R\), the polar factor
of \(H\) is \(LR^{\mathsf T}\). `det_one_add_border_polar` computes
\[
 2^{-(k+1)}\det(1+LR^{\mathsf T})
    = \texttt{realColumnWeight}(x,u)^2 .
\]
This identifies the square of the weight from the real column integral
calculation by elementary matrix operations.

Index the first row by zero and the lower rows by \(i+1\). The two matrix
equations give
\[
 L_{i+1,j}=\frac{x_i v_i}{u_j^2-x_i^2}L_{0j},\qquad
 (L+R)_{i+1,j}=\frac{v_i}{u_j-x_i}L_{0j},\qquad
 (L+R)_{0j}=(1+t/u_j)L_{0j}.
\]
Extract the displayed row and column factors from the determinants
of \(L\) and \(L+R\). The remaining determinants are the bordered
Cauchy determinants on the squared and original lists respectively.
`borderCauchy_det_add_div` and `borderCauchy_det_sq` compare them.
Finally, \((1+LR^{\mathsf T})^{\mathsf T}L=L+R\) and \(\det L\ne 0\)
give the formula. The argument never divides by a singular vector entry.

`columnDomain_disjoint` verifies the disjointness condition for
the spectral coordinates in `KPArchRankOneSpectrum` by nonvanishing
of each squared column entry.
