# Stable levels and the open-cell unit

For an open subgroup \(K\) and a continuous automorphism \(\theta\),
`stablePart` is \(K\cap\theta^{-1}K\). Suppose \(\theta\) preserves
the inducing parabolic \(Q\) and the opposite radical \(U\), with
\(Q\cap U=1\). If every \(k\in K\) factors as \(qu\) for \(q\in Q\)
and \(u\in U\cap K\), the same holds for `stablePart`. Indeed, factor
\(\theta(k)\) as well. Uniqueness of the \(U\)-factor forces
\(\theta(u)\in K\). For an involution the intersection is invariant.
It is compact when \(K\) is compact, since an open subgroup is closed.
Consequently cofinality of factored compact open subgroups gives
cofinality of invariant ones.

`LeviCompatibility.induce_cell` transports an open-cell section at
an invariant level. On \(QK\) parabolic covariance reduces the identity
to evaluation on \(K\). Outside \(QK\) both sections vanish.

`LeviCompatibility.cell_unit` uses this identity for the normalized
unit of `General.OppositeCellUnit`, with compatible automorphisms
on the two parabolics and a common Levi chart. Under the hypotheses
of that construction and involutivity of the ambient automorphism,
choose a single invariant factored level small enough for the vector
and its image. Both formulas for the unit now divide by the same
volume of \(K\cap U\). The Jacquet transport acts on representatives,
so the two maps agree exactly. This internal calculation isolates
the contribution of the unit to the comparison in AGIKMS Appendix B.
