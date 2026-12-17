# Finite adelic tests for the split order

Let $\Lambda$ be a full rational order stable under an involution $\sigma$.
For a unit $a$ and positive integer $M$, let $W$ be the inverse image of
$M\Lambda$ by multiplication on the left by $a$. Suppose $W$ is stable under
$\tau$ and $WW\subseteq 2W$, and write $\Gamma$ for the resulting subring
`IsEvenFrameLattice.order` of `HermitianSplitOrder`.

Write $V_M$ for `completedWeightedFrameLattice` at level $M$,
the inverse image of $M\widehat\Lambda$ under left multiplication by
$1\otimes a$ in the finite adelic algebra. `completed_skew` proves that every
$x\in\widehat\Gamma$ satisfies $x-\tau(x)\in V_{2M}$, with $\tau$ extended
to that algebra. `mem_completed_of_split` proves the converse for $x\in V_M$.

These tests follow from the integral ones by closure and approximation.
`twice_weightedFrameLattice` identifies the doubled lattice using the inverse
of $a$. To detect rational membership in the completed order, the proof uses
`closure_intSpan_diagonal` and `diagonal_mem_adelicIntegralSpan_iff` in an
order basis. Dividing by $M$ then detects rational membership in $V_M$.
The sets $V_M$ and $V_{2M}$ are open and closed by
`adelicFrameOrder_compact_open` and continuity of multiplication. Thus the
skew test extends by closure from `IsEvenFrameLattice.skew_part_mem`.
For the converse, a point satisfying both tests can be approximated by
rational elements satisfying them simultaneously, by
`denseRange_finiteAdeles_algebraMap` in each basis coordinate. Those elements
belong to `frameSplitLattice` and hence to $\Gamma$.
