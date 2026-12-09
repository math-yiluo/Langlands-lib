# Terminal Jacquet factors for a common-end ladder

`KPCuspidalSegment.commonEndLadderTerminalRefinement` isolates the final
member of each segment in the ladder \([b,b],[b-1,b],\ldots,[b-k+1,b]\) on a
fixed cuspidal line. The one-member segment gives a one-block row in the
refinement. The row at each index agrees with the terminal split shape
of the segment at that index.

`KPMultisegmentOrdering.exists_genuineTensor_terminalRefinementJacquet`
takes a genuine tensor of socles of a nonempty ordered multisegment, with a
comparison whose cochain is identically one. The rows of the refinement
must agree with the single-segment terminal splits, and the last members
must all have the same weak class. The theorem assumes the product
calculus, weak uniqueness of tensor factors, existence of segment socles,
and the rankwise length formula for the relative Jacquet module on the
refinement. It gives a genuine tensor presentation of that relative
Jacquet module with a cochain-one comparison and with the given weak
class at every terminal index. For the common-end ladder the class is
that of the member at \(b\).

For the shape comparison, a row of length one is unchanged by the
terminal split. In a row from a segment of length \(m>1\) and cuspidal rank
\(d\), both cuts have sizes \((m-1)d\) and \(d\).
In the Jacquet argument, the selected block is last in each row. The
single-segment Jacquet formula gives an irreducible tensor along each
row and identifies its terminal class. The length formula gives length
one for the entire relative Jacquet module. Rankwise tensor extraction
recovers a tensor presentation on the flattening and transports the
terminal classes.

The relative Jacquet comparison and segment split are from Kaplan, Lapid
and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*,
Propositions 5.1 and 7.2, pp. 1068 and 1082.
