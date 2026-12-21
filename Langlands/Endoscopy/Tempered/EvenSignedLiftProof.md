# Connected signed lifts in even special orthogonal groups

`Langlands.Endoscopy.Tempered.evenSignedLift` proves
[`EvenSignedLiftStatement`](EvenSignedLiftStatement.md). For every block
chart in the statement, every signed block permutation lifts, with the
prescribed action on the residual group. For a chart using either split
wing, the action lifts exactly when the sum of the widths of the negative
blocks is even.

## The paired matrix and its determinant

For cuts \(c\), let \(I\) consist of the cells \((k,i)\) with block endpoint
\(k\) and offset \(0\le i<d_k\), where \(d_k\) is the width. On two copies
of \(I\) the GL product acts by
\[
  L(a)=\operatorname{diag}(A,(A^{-1})^{\mathsf T}),\qquad
  A=\operatorname{diag}_k(a_k).
\]
Write \(S\) for the exchange of the copies. The hyperbolic pairing of \(x,y\)
is \(x\cdot Sy\).

For a signed block permutation \(D=(\sigma,e)\), `V` sends the basis vector
of an output cell \((k,i)\) to the following input vector. If \(e_k=0\),
it takes the cell \((\sigma k,i)\) on the same side. Otherwise it takes
\((-1)^i\) times the cell \((\sigma k,d_k-1-i)\) on the opposite side.
The permutation commutes with \(S\), and the two sides have the same
weights. Thus \(V\) commutes with \(S\). Its columns have disjoint supports
and squared weights one, so \(V^{\mathsf T}V=1\). Together these identities
imply that \(V\) preserves the hyperbolic pairing.

`sign_exchange` identifies the cells with \(I\times\{0,1\}\) and computes
the sign of the side exchanges by multiplying over \(I\). Each negative
block contributes \(d_k\) transpositions. Both the reversal of the offsets
and the permutation of the blocks act identically on the two sides, so
their combined sign is a square. The product of the weights is also one,
by pairing opposite cells. Consequently `V_det` gives
\[
  \det V=(-1)^t,\qquad t=\sum_k e_k d_k\pmod 2.
\]

The cell permutation and weights agree under `incl` with the outer two
sets of cells of the odd orthogonal construction in
[`SplitBCSignedLiftProof`](SplitBCSignedLiftProof.md). For each entry of
\(L(a)V\) or \(V L(D\cdot a)\), only one summand can contribute.
`intertwine` applies `SplitBCSignedLift.coord_rho` to those entries, with
the middle matrix set to the identity, giving
\[
  L(a)V=V L(D\cdot a).
\]
Here \(D\cdot a\) is `SignedBlocks.act`, including the signed antidiagonal
in the pinned inverse transpose. The forward conjugation therefore uses
\(V^{-1}\).

## Split wings

Take the completed cuts `c.finish` and the basis `Wing.basis c r` of
[`EvenOrthogonalWingLeviProof`](../Classical/EvenOrthogonalWingLeviProof.md).
In this basis `Wing.rep_embed` identifies the Levi action with \(L(a)\).
By `Wing.adjoint` the adjoint of \(V\) is \(SV^{\mathsf T}S=V^{\mathsf T}\).
This realizes \(V\) in the full orthogonal group (`wingRep`), and
`wingRep_special` tests membership in the special group by its determinant.

To see that another representative cannot change this test, let \(g\) be
an isometry commuting with every \(L(a)\). Taking \(a_k=2I\) for every
block gives diagonal blocks \(2I\) and \(2^{-1}I\). The upper right block
of \(g\) vanishes since \(2^{-1}-2\ne0\) in characteristic zero. Write
\(X,Y\) for its diagonal blocks and \(X'\) for the upper left block of
\(g^{-1}\). Then \(XX'=1\), and `Wing.rep_dual` gives \(Y=(X')^{\mathsf T}\).
The triangular determinant formula now gives \(\det g=1\)
(`centralizer_special`). For any connected representative \(v\) acting by
forward conjugation, the product \(Vv\) commutes with all \(L(a)\).
Thus \(V\) itself has determinant one, proving necessity. Conversely, for
\(t=0\), \(V^{-1}\) supplies the connected lift. This argument treats both
roots \(r\) and allows permutations involving the final block.

## The residual group

Let \(l\) be the last common cut, or zero for empty cuts. The bijection
`slots` partitions the \(m\) hyperbolic positions into the cells before
\(l\) and the remaining positions \(l+j\), using the interval lemmas of
[`SplitBCLeviProof`](../Classical/SplitBCLeviProof.md). `order` and `frame`
put the two copies of the cells first and then the residual space, including
both binary coordinates. This is the decomposition used in
[`EvenOrthogonalBlockLevi`](../Classical/EvenOrthogonalBlockLevi.md).
Reindexing the pairing sum gives the orthogonal sum of the paired form and
the smaller rational form. In this basis `joined` acts by a matrix on the
paired part and a residual isometry on the rest. `joined_diag` identifies
\(L(a)\oplus h\) with `Cuts.blockAction` by expanding the block rows and
reading coordinates through pairings against the opposite axes.

Set \(k=1\) for even parity and \(k=\epsilon\) for odd parity in the
residual group. `blockRep` acts by \(V\oplus k^{-1}\). Both factors have
determinant \((-1)^t\), using `det_epsilon` for the reflection, so their
product is one. The identity \(h k^{-1}=k^{-1}(khk^{-1})\) gives precisely
`evenResidualAction` after passing to the inverse representative. The
binary plane remains available when \(l=m\).

## Transport to the given charts

`pull` takes a matrix point to a rational isometry via the inverse of
`Comparison.specialEquiv` from
[`EvenOrthogonalLeviProof`](../Classical/EvenOrthogonalLeviProof.md).
Its entry formula and the chart hypotheses identify every column of the
pulled-back action with the computed one. The argument uses only the
supplied chart and its entries. In particular, the condition on the flag
in the first assertion needs no further use once that chart is given.

`chart_lift` transports the inverse of the constructed isometry back to
matrix points and uses injectivity of `pull` to verify forward conjugation.
The chart is onto, `SplitBCSignedLift.act_surjective` covers the GL factors,
and the residual action is an automorphism. Hence conjugation carries the
Levi onto itself, as required by `GenericIntertwining.Lift`.
