# The rank-one Bruhat identity for elementary matrices

The module `Langlands.Group.GL.RankOneBruhatMatrix` proves the Bruhat
factorization of a lower times an upper elementary matrix, at two distinct
coordinates \(i\ne j\) of \(\mathrm{GL}_r(F)\) over a field \(F\).

- `twoPointDiagonal i j a b` is the matrix
  \(1+(a-1)E_{ii}+(b-1)E_{jj}\). For \(i\ne j\) it is the diagonal matrix
  with \(a\) at \(i\), \(b\) at \(j\) and \(1\) elsewhere (for \(i=j\) its
  entry at \(i\) is \(a+b-1\)). It is written through elementary
  matrices so that products can be expanded with the rules
  \(E_{kl}E_{lm}=E_{km}\) and \(E_{kl}E_{l'm}=0\) for \(l\ne l'\).
- `transvection_lower_mul_upper`: for \(d=1+cb\ne0\),
  \[
   (1+cE_{ji})(1+bE_{ij})
    =(1+\tfrac bd E_{ij})\,\operatorname{diag}(d^{-1}\text{ at } i,\ d\text{ at } j)\,
     (1+\tfrac cd E_{ji}).
  \]
  This is the \(2\times2\) identity
  \(\begin{pmatrix}1&0\\c&1\end{pmatrix}\begin{pmatrix}1&b\\0&1\end{pmatrix}
   =\begin{pmatrix}1&b/d\\0&1\end{pmatrix}\begin{pmatrix}1/d&0\\0&d\end{pmatrix}
    \begin{pmatrix}1&0\\c/d&1\end{pmatrix}\)
  placed at the coordinates \(i,j\). The proof expands both sides into
  elementary matrices (`Matrix.transvection` is \(1+cE_{ij}\)) and compares
  entries.

## Provenance

This is the rank-one case of the Bruhat decomposition of \(\mathrm{SL}_2\),
derived here directly for matrices.
