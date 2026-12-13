# Detecting linkage in irreducible products of segment heads

For a nonarchimedean local field package `F` and its topological data `T`,
`IrreducibleSegmentHeadPairs F T` is a condition on products of two actual
segment heads. Whenever the normalized product is irreducible, the two
segments are unlinked and interchanging the two blocks gives an isomorphic
product. The heads are irreducible quotients of the increasing segment
inductions. The condition quantifies over both the segments and the chosen
representatives of their heads.

This internal predicate packages the two local steps needed for the necessary
direction of the linkage criterion. It is an assumption of `unlinked` below.
The argument adapts `SegmentSocleCriterionAssembly` to heads and to
`AllFieldBZ` local fields, using `AdjacentSegmentSwapLifting` for regrouping.

## From two factors to arbitrary products

`IrreducibleSegmentHeadPairs.unlinked` proves that under this condition every
irreducible normalized product of segment heads has pairwise unlinked segments.
It holds for every length, including zero and one.

Regroup an adjacent pair as a single block. Each new block is a nonzero
product of heads. Indeed, the head factors are nonzero by irreducibility, and
inducing the top subrepresentation in any slot gives a nonzero subrepresentation
of the product. If the merged pair were reducible, take a nonzero proper
subrepresentation and induce it in that slot. It remains nonzero and proper
because forming the external tensor with the other nonzero blocks and then
inducing both reflect inclusion of subrepresentations. This contradicts
irreducibility of the regrouped product.

The pair condition therefore rules out linkage in adjacent positions. It also
gives the isomorphism for swapping those two factors, which lifts to the full
product by `AdjacentSegmentSwapLifting.lift`. For two positions farther apart,
swap the earlier one with its successor. Irreducibility is preserved and the
distance drops by one. Induction on this distance proves the claim in increasing
order. Symmetry of linkage and the fact that a segment is never linked to itself
cover the other cases.
