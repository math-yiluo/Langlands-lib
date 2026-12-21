# Odd special orthogonal points in antidiagonal coordinates

`Langlands.Endoscopy.SplitBC.OddOrthogonal.realization K n` realizes
`SplitBC.points .oddSO n K.Carrier` by the [split odd orthogonal
chart](OddOrthogonalRationalChart.md). It includes the multiplicative
homeomorphism `equiv` in all ranks. The comparison works over any
topological field of characteristic zero with continuous ring operations.

The antidiagonal form $J$ and determinant cut follow Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2 pp. 16–17,
Appendix A.3 pp. 140–141 and Appendix C.1 pp. 165–166
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The coordinate comparison below is derived from these equations and the
Library's quadratic model.

* The scheme uses row vectors. Write $Q$ for the matrix of the quadratic
  form $z^2+\sum_i x_i y_i$ and $P=Q+Q^t$ for its polar matrix. The defect
  $gQg^t-Q$ is alternating precisely when $gPg^t=P$, since the sum with
  its transpose determines twice each diagonal entry. `field_mem`
  transports the alternating condition and determinant through the
  global sections isomorphism at the base field.
* `order` puts the axis in the middle and reverses the right hyperbolic
  vectors. With $r$ the resulting reindexing and $S$ the diagonal matrix
  multiplying the last $n$ coordinates by two, `scaled_polar` proves
  $S r(P) S^t=2J$ entry by entry. This is the scale from
  [the odd lattice](SplitBCOddLattice.md). Thus $x=S r(g) S^{-1}$
  preserves $J$ in the row convention exactly when $g$ preserves $P$.
  Because $J^2=1$, exchanging the two factors in $(xJ)(x^tJ)=1$ gives
  the equivalent column equation $x^tJx=J$. Neither reindexing nor
  conjugation changes the determinant.
* `embedding` performs inclusion, reindexing and inner conjugation on
  group schemes. It is a monomorphism and hence a closed subgroup here.
  `embedding_val` computes its value on field points. Bijectivity of the
  coordinate change and the matrix test give the exact range `mem_range`.
  The closed subgroup homeomorphism on rational points, followed by
  the general linear point homeomorphism restricted to this range, gives
  `equiv` with the matrix subgroup topology.
