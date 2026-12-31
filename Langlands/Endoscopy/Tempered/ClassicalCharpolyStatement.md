# Characteristic polynomials and the three classical slice invariants

`Langlands.Endoscopy.Tempered.ClassicalCharpolyStatement` describes the
fibers of the matrix invariants in `SplitIncidentChoiceStatement` and
`ClassicalIncidentChoiceStatement` by spectral data. It is an auxiliary
step toward using regular slices in the character comparison of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and
Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3, Appendix
D.4, pp. 188–189. The description combines Newton's identities with the
specific powers, quadratic twists and paired sum of those invariants.

Let $F$ be any field of characteristic zero. In each of the following
Lie algebras take two elements $X,Y$. The statements apply even when
they are singular or have repeated eigenvalues.

* In the split symplectic model of size $2n$ and the split odd special
  orthogonal model of size $2n+1$, equality of the traces of powers
  $2,4,\ldots,2n$ is equivalent to equality of characteristic polynomials.
* For `EvenOrthogonal.lieSpace` of size $2m+2$ and $d\in F^\times$,
  write $J=\mathrm{gram}(m,d)$. The invariant consists of the traces of
  powers $2,4,\ldots,2m$ and $P(JX)$, where $P$ is `pfaffianSum` with
  the indexing `evenPairs m`. Equality of invariants is equivalent to
  equality of characteristic polynomials **and** $P(JX)=P(JY)$.
* For `UnitaryRegular.lieSpace` of size $n$, let $a\in F^\times$ be a
  nonsquare and $E=F[\sqrt a]$. For $1\leq k\leq n$ put $u_k=\sqrt a$
  for odd $k$ and $u_k=1$ for even $k$. Equality of the $n$ quantities
  $$\tfrac12\operatorname{Tr}_{E/F}\big(\operatorname{tr}(u_k X^k)\big)$$
  is equivalent to equality of characteristic polynomials over $E$.

These are equalities of invariants. Identifying the geometric orbits in
a fiber requires a further argument.
