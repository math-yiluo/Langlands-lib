# Selection at a split plane with a full pair occurrence

The bottom and extension data in `PairOccurrence.MixedPlane` use the [selection segment for actual occurrences](MixedSelectionTable.md).

This is a derived comparison for Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§7.6, proof of Lemma 7.6.1 on p. 134, using the even predecessor in
Theorem C.4.4(2). It relates `PairOccurrence.MixedSelectionTable` to `MixedPlane.TableModel`
when the chain has equal bottom and top lengths.

`Bottom` retains the bounded segment, the multiplicity bound for its
shortened induction and the models for the powers that occur in this
comparison. For bottom multiplicity $2+2l$, `Bottom.models` requires
a model only when the two-copy member $s$ occurs in the full pair
induction from the stripped member $b$ and the two $l$-th powers on
$s$ and $b$ give the original and shortened singletons respectively.
This occurrence condition remains in force for $l=0$.
`Bottom.segment` passes these models directly to `Segment.models` and
uses the equality of lengths to rule out all strictly higher positions.
`selectBottom` applies the selection
table statement with that segment to the first row in case (c).

`ExtensionData` takes the ambient pairing comparison, the inverse relations
for the two Aubert maps, compatibility with the duality and standard
quotient, the ambient Jacquet data and inputs for its setting, and the
catalog label of the plane block. Its character identity uses the original
positive induction. It requires bottom models for the enlarged chains of
the same dimensions and multiplicity.

`ExtensionData.table` takes a result of selection on the same diagrams.
The inverse relations give the two forward maps after applying the inverse
permutation of the Jacquet table. A change of rank by a classical Levi
preserves the family and the parity of the standard degree. Restoring the
GL pair therefore keeps the plane in the family of the base. The projection
acts identically on each of these plane inputs, preserving the character
identity. The selection result identifies the scope and supplies support.
The original presentation likewise keeps the ambient dual occurrence in
the family of the inducing occurrence. The ambient laws identify its block
multiset, and the same selection table statement gives its even predecessor.

The selection table, bounded calculation and projection statements and the
system of actual Jacquet comparisons are explicit hypotheses throughout
the applications to the two rows.
