# Co-tempered intertwining on the common table

This is an internal application of the scalar-to-distribution implication in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, Lemma 1.10.2 and Remark 1.10.3,
to the passage from Theorem 1.10.5 to Corollary 1.10.7. It takes the
[co-tempered stage](Induction.md) as input. It makes no unitarity assumption
on the co-tempered packet and does not construct the packet.

For any presentation, the marked occurrence bijection and multiplicity one
of the target make the constituent label injective on the dependent sum of
all marked summands, by `TraceScalarProof.label_injective`.
`separated_counts` first fixes one inducing occurrence and compares the
second coordinates. This gives multiplicity one for induction from its
label. For distinct inducing labels, equality of constituent labels would
identify the first coordinates and hence the inducing labels. This proves
disjointness for every choice of counts.

`LocalSystem.componentBridge` applies this argument to the counts realized
by the scalar assertion. It also proves `CoRelations` by applying
[`alir_of_scalar`](SummandTrace.md) to ECR2 and the action on summands.
The trace over each split induction sums the scalar times the character
over its summands. Reindexing by packet occurrences yields the packet
formula for every test. [Local intertwining](LocalIntertwiningProof.md)
identifies the matching endoscopic formula on the specified component.
The trace direction itself requires no separation or regularity argument.

For the converse at a multiplicity-free target, `scalar_iff_alir_of_free`
requires regularity of the Haar measure and ECR2. Compatibility in the
distributional assertion gives realized counts at each presentation. The
[trace-to-scalar theorem](TraceScalarProof.md) gives the action for the
resulting splitting. This specialization uses multiplicity one of the
whole target packet, a stronger assumption than the two separation
conditions in Lemma 1.10.2.

`PointCoStage` records the two character relations and distributional
intertwining with the indices of the subgroups of points, multiplicity one
and the scalar action on summands. For tables with trivial split endpoint,
`pointCoStage_iff` identifies this with the co-tempered stage on the row
system. It uses `componentBridge` in the forward passage from scalar to
distribution and [relations_row](LocalAubertRangeProof.md) for the change
of matching coordinates. The operators and their scalar actions are the
same in both coordinates.
