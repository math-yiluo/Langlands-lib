# Rational chart for split odd special orthogonal groups

`Langlands.Endoscopy.SplitBC.OddOrthogonal.chart F n` is a
`Classification.LocalGroup.RationalChart` for every characteristic-zero
field $F$ and every natural number $n$. It uses the full determinant-one
isometry group of $z^2+\sum_i x_i y_i$ from `OddOrthogonalMatrix`.
[Connected reductivity and maximality](../../GroupScheme/OddOrthogonalMatrix/CharZeroReductive.md)
hold also for $n=0,1$. Since the diagonal torus is split, its maximality
among tori gives maximal splitness.

The cocharacter `weights F n d` has exponents $d_i$ on the first members
of the hyperbolic pairs, $-d_i$ on the partners and zero on the axis.
The chart uses $d_i=n-i$ with $0\leq i<n$. The proof `generic` works over
arbitrary fields. By `OddOrthogonalMatrix.mem_roots_iff`, a short root
pairs with this cocharacter as $\pm d_i$, and a long root as a difference
of signed exponents at distinct indices. These integers are all nonzero
since the $d_i$ are positive and pairwise distinct. In rank zero there
are no roots.

The group and positive system follow Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17, Appendix A.3
pp. 140–141 and Appendix C.1 pp. 165–166 (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The exponents are an internal choice positive on each displayed simple
root $e_i-e_{i+1}$ and on the last $e_n$ in one-based numbering.
This file constructs the scheme chart in hyperbolic coordinates. The
comparison with the antidiagonal matrix group and flag stabilizers is
separate.
