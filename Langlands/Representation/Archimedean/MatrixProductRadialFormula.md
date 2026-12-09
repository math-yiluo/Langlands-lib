# Radial trace formula on a product of matrix Lie algebras

Let \(U\) be the complex enveloping algebra of a finite product of
\(\mathfrak{gl}_n(\mathbb C)\), with matrix units \(E_{v,ij}\) in block \(v\).
In a commutative complex algebra \(R\), let \(a_{v,i}\) have unit differences
within each block. Let \(D_{v,i}\) be complex derivations of \(R\) that
commute within each block and satisfy
\(D_{v,i}a_{w,j}=\mathbf1_{v=w}\mathbf1_{i=j}a_{w,j}\).
Assume the linear map \(T:U\to R\) satisfies
\(a_{v,j}T(E_{v,ij}u)=a_{v,i}T(u E_{v,ij})\) and
\(T(E_{v,ii}u)=D_{v,i}T(u)\).

Write \(\delta_v\) for the Vandermonde determinant at \(a_v\), let
\(\delta=\prod_v\delta_v\), and let \(C_{v,r}\) be the block Gelfand
element `Kostant.gel`. For central \(z\), `MatrixProductRadialFormulaStatement`
asserts

\[
  \delta\,T(C_{v,r}z)=q_r(D_{v,\bullet})\bigl(\delta\,T(z)\bigr),
\]

where \(q_r\) is `matrixRadialPolynomialSymbol` over \(\mathbb C\).

The proof uses the coordinate Lie inclusion to transport
`VermaCentral.gel` to `Kostant.gel`. It restricts \(T\) to the block
after right multiplication by \(z\) and scales by
\(\prod_{w\ne v}\delta_w\). Centrality supplies the twisted trace
identity for this restriction. Each \(D_{v,i}\) annihilates the scaling
factor by the product rule and the Vandermonde factorization, so the
diagonal derivative identity also holds. Applying `matrixRadialTraceFormula`
in block \(v\) gives the displayed formula.
