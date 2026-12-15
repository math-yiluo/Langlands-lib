# Reduction of the two moving frame columns

`HasReducedFrameColumns` concerns the inverse action of the adelic stabilizer of `frameRepresentative` in rational coordinates $e$. For every stabilizer element there are a dyadic scale $r=2^n$, a first rational plane column $x$ and $2^n$ distinct rational plane columns $y_j$. Each pair has the Gram triple of the standard plane columns for `framePlanePair`. The images of the diagonal triples $e(0,x)$ and $e(0,y_j)$ under inverse evaluation, after multiplying just their real parts by $r$ and $1/r$ respectively, lie in a single compact set independent of the stabilizer element. If $n>0$ the standard plane columns are hyperbolic.

`IsAdaptedFrameSplitting.reduced_columns` proves this for adapted coordinates, unit coefficient and level, and a second-kind involution on a finite dimensional simple rational algebra in which every nonzero element is a unit.

The proof extends the splitting to the real and finite factors. By `IsFrameSplitting.restrict` each inverse action induces a right linear equivalence of the perpendicular plane. These equivalences realize the rational Gram pairing since the frame pairing commutes with extension and is preserved by the action. Their product preserves `columnHaar` by `measurePreserving_splitFrameAction` and `IsFrameRestriction.paired_measurePreserving`.

The real and finite plane pairings are continuous, and the real pairing scales separately in each variable. Hence `hasBinaryReduction` applies. A central element moved by the involution yields a nonzero skew difference, so `HasBinaryReduction.many` gives the required multiplicity. The compact sets on the planes map continuously into the adelic triples via the two extended coordinate maps.
