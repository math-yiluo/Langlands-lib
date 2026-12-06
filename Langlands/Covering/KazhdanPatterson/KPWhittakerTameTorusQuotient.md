# Tame torus cosets for the Kazhdan–Patterson Whittaker calculation

`kpWhittakerTameTorusQuotientEquiv` identifies the covered diagonal torus
modulo the tame inducing subgroup with the additive quotient
`KPWhittakerLatticeQuotient`. It sends a torus element to the class of the
normalized orders of its diagonal coordinates.

Write \(d=2c+1\) and \(m=rd-1\). If the diagonal orders \(x_j\) are
congruent to \(k\) modulo \(n\) and \(n\) divides \(mk\), then
\(d\sum_j x_j\equiv drk\equiv k\pmod n\). Conversely, the lattice
congruences allow \(k=d\sum_j x_j\), and summing them gives
\(mk\equiv 0\pmod n\). This proves the equivalence between the lattice
test and the tame torus subgroup test.

The order of \(a^{-1}b\) is the difference of the order vectors of \(b\)
and \(a\). Thus equality of order classes agrees with equality of torus
cosets. Every order vector is realized by a diagonal matrix whose
entries are powers of the uniformizer, and `torusSection` lifts that
matrix to the covered torus.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS
59 (1984), §I.1 and §I.3, especially the lattice on printed p. 77
(PDF p. 44). Literature ID `kazhdan-patterson-1984-metaplectic-forms`,
SHA-256 `0f91142e8fc3814981fb77e3a3f05a7359ebd4a5e9afdf5386eb357cb4f2b57e`.
