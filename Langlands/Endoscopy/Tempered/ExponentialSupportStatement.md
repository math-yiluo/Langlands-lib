# Support of an ultrametric matrix exponential

Let \(F\) be a complete nontrivially normed ultrametric field of
characteristic zero. For \(n\times n\) matrices over \(F\),
`ExponentialSupportStatement` gives a neighborhood of zero on which
\[
  \operatorname{supp}(\exp X-1)\subseteq R
  \quad\Longleftrightarrow\quad
  \operatorname{supp}(X)\subseteq R
\]
for **every** transitive relation \(R\) on the index set. Here support is
the set of positions of nonzero entries. In particular, if \(g\) is an
invertible matrix with \(g=\exp X\) on this neighborhood, then

* \(g\) is upper unitriangular exactly when \(X\) is strictly upper triangular.
* \(g\) is lower triangular exactly when \(X\) is lower triangular.

The statement also gives equivariance under conjugation and agreement
with the polynomial exponential on nilpotents, without any size bound
in either identity. The exponential is `NormedSpace.exp` throughout.

This is a matrix calculation for the exponential subgroups in Varma,
Lemmas 5–6. It identifies the two triangular directions that enter the
regular coefficient calculation of AGIKMS, Appendix D.4.
