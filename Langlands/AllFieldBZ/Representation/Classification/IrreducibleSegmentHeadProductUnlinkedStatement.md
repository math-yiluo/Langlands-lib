# Nonlinkage forced by irreducibility of a product of segment heads

Let $F$ be a nonarchimedean local field in universe zero. Fix any finite
ordered list of segments of total degree $n$ and a smooth representation
for each segment, of the corresponding degree. Suppose each representation
is a head of its segment, namely an irreducible quotient satisfying the head
condition for the increasing segment induction. If their normalized product
is irreducible, no two of the segments are linked.

`IrreducibleSegmentHeadProductUnlinkedStatement` is the necessary condition
complementing `UnlinkedSegmentHeadProductIrreducibleStatement`, here for the
local field package obtained from the field instances. It includes the empty
list, for which the conclusion is vacuous. The internal formulation isolates
the linear implication used in comparing metic products with genuine products.
The two-factor input can be studied on the one-fold cover through the segment
and induction comparisons of `OrderOneMultisegmentProof`.
