# Determinants of signed lifts in even special orthogonal groups

Fix a p-adic field \(F\) and the connected group `MatrixModel.points m d`
of the quasi-split quadratic form with binary plane of parameter \(d\).
`EvenSignedLiftStatement` describes the existence of representatives in
this group for the two coordinate systems of `EvenLeviTopologyStatement`.
In both assertions the action is forward conjugation on the actual Levi
subgroup. Its GL part is `SignedBlocks.act`, with the pinned inverse
transpose on negative blocks. Write
\[
 t=\sum_k e_k d_k\in\mathbb Z/2
\]
for `D.parity`, where \(d_k\) is the width and \(e_k\) the sign bit.

* For a flag without a wing or with last cut \(m\), take any
  `IsEvenBlockChart`. For each width-preserving signed permutation of the
  GL blocks there is an `IsEvenBlockLift`. It acts on the residual group
  by `evenResidualAction t` through `Comparison.specialEquiv`. This is
  the identity for \(t=0\) and conjugation by `EvenOrthogonal.epsilon` for
  \(t=1\). The residual space includes the binary plane.
* For either wing \(r\) with \(r^2=d\), take any `IsEvenWingChart`.
  The GL widths here include the last block ending at \(m+1\).
  An `IsEvenWingLift` exists if and only if \(t=0\). In the overlap
  where the last cut before \(m+1\) is \(m\), this allows the final
  width-one factor to move among the other width-one factors. The first
  assertion concerns permutations leaving the residual group in place.

The determinant calculation comes from the hyperbolic pairs in
`Cuts.pairedAction`. Permuting pairs contributes a square of a sign.
Exchanging the two spaces in a pair of width \(d_k\) contributes
\((-1)^{d_k}\), and a basis change together with its dual has determinant
one. A residual reflection contributes the missing minus sign when needed.
In wing coordinates the GL blocks exhaust the space. An isometry
centralizing all their scalar matrices preserves the two spaces of each
pair separately and acts there by mutually dual maps, so cannot change
the determinant of a representative.

This is the matrix counterpart of the connected Weyl condition of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7 pp. 23–24 and Remark D.2.2 p. 182. It concerns the action on the
Levi. It makes no claim of classification of normalizer cosets, equality
with a chosen Tits representative, or invariance of a packet pairing.
