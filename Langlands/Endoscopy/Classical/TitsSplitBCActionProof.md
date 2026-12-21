# Action of the prescribed lifts in split types B and C

`BC.actionStatement` proves `BC.ActionStatement` in `TitsSplitBCAction`.
By `BC.geometry` in `TitsSplitBCGeometryProof`, the specified matrices
transport the standard Levis. By `BC.rangeStatement` in `TitsBlocksProof`,
each signed permutation corresponding to a block map is relative.
The extension flag is false on
both sides, and both types satisfy `Frame.Allows` since neither is even
orthogonal. Thus `Frame.lift` gives a lift, `Frame.read_lift` gives its
matrix, and `BC.acts_of_read` determines its action.

The computation in [TitsSplitBCActionEntries](TitsSplitBCActionEntries.md)
recovers the target Levi coordinates from the matrix equation
$Y N = N X$ for the prescribed representative $N$. The sign comparisons
in [TitsSplitBCActionSigns](TitsSplitBCActionSigns.md) show why a reversed
block gives the pinned inverse transpose and why the scalar on the
residual block cancels.

For a signed block permutation of a single flag, apply the existence part of
the range statement to `BlockMap.ofSelf`. Its corresponding absolute signed
permutation is relative and the preceding construction supplies a lift.
The action on GL factors reduces by definition to `SignedBlocks.act`, and
the residual cast along equality of a cut with itself is the identity.
This gives `Tempered.IsSplitBCLift` with the same matrix.
