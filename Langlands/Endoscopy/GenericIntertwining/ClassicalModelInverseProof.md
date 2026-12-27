# The inverse law on the p-adic classical matrix models

`classicalModelInverse` proves `ClassicalModelInverseStatement.{u,v,a,l,g,d}`.
For every section \(f\) and group element \(y\), the conclusion is
\[
  \bigl(R_{P'}(w^{-1},w\pi)\,R_P(w,\pi)f\bigr)(y)=f(y).
\]
It covers the split symplectic and odd special orthogonal groups, the
quasi-split unitary and even special orthogonal groups, and the full even
orthogonal group.

The proof applies `classicalModelInverse_of_product` to `classicalModelProduct`.
The [reduction](ClassicalModelInverseReduction.md) identifies the composite
representative with the identity, proves that the direct scalar is `1` by
empty inversion sets, and uses `normalizedIdentityOn` to evaluate the
resulting operator.

This specializes the product formula of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Proposition 1.7.2, p. 25. The source treats an
irreducible tempered representation and its twists. The Lean statement is
pointwise in the representation and uses the explicit model and parameter
data, irreducibility, GL-block occurrences, and the same-Levi multiplicativity,
conjugation and diagonal identity hypotheses of `ModelInverse`.

Source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
