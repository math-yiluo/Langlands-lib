# Conjugating the signed block translates

`Langlands.Stabilization.Global.simpleOrbit` proves the
[ambient orbit statement](SimpleOrbit.md). Its input from classical group
geometry consists of the range and action theorems for signed maps of blocks.

For the split symplectic and odd orthogonal cases, `BC.rangeStatement`
produces a signed permutation for the given block map $B$. The representative
in [the split action theorem](../../Endoscopy/Classical/TitsSplitBCAction.md)
conjugates the source Levi to the target Levi. Applying the subgroup
inclusion to its action formula gives the required ambient conjugacy.
For the unitary case first choose the simultaneous charts from
[`Unitary.action`](../../Endoscopy/Classical/TitsUnitaryActionProof.md),
then use `Unitary.rangeStatement` and the action formula in these charts.
This formula already gives equality in the ambient unitary group and
includes field conjugation on the flipped blocks. Both constructions
transport the residual point along the equality of the last cuts.

For even special orthogonal groups, the proof uses two clauses of
[`Even.actionStatement`](../../Endoscopy/Classical/TitsEvenAction.md).
Both produce a conjugating element in the full isometry group. This
suffices for `OrthogonalOrbit` regardless of the determinant.

* On block charts, `widen` keeps the cut positions and raises the rank
  to $m+1$. The split range theorem gives a signed permutation fixing the
  residual axes. Since the last cut is at most $m$, the final axis is
  residual. `Even.Chart.corresponds_of_bc` can therefore change its sign
  according to either value of $z \in \mathbf Z/2$. The block action
  formula gives `B.act` on the general linear factors and
  `evenResidualAction z` on the residual point.
* On wing charts, `finish` inserts the last cut $m+1$, leaving no
  residual axis. Apply the split range theorem to the finished cuts
  and use `Even.Chart.corresponds_of_bc` with $z=0$. The two wing roots
  $w,w'$ already lie in the base field, so we use that field as the
  splitting field and take $r=w$. Since $(w')^2=w^2$, choose $o=0$ if
  $w'=w$ and $o=1$ if $w'=-w$. This separate sign tells the wing action
  formula whether to interchange the final pair of axes. In either case
  the action on the chart coordinates is `B.act`.
