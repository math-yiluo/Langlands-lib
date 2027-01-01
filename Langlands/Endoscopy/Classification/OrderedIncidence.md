# Geometric support on the original ordered rows

Fix a cut of a measured ordered atlas. The ambient chart uses `rowDatum`,
including its adjustment of the absolute factor, and the Levi charts are
`LeviRows` on the full original orbit lists. The cut and its Weyl labels
are those of [OrderedPartition](OrderedPartition.md). The separation of
labels from target cuts matters in the sum of Xu, Appendix A, (A.2),
pp. 946–948. The construction here is internal to the rational row model.

## One label

`Datum.Line` specifies a Levi inclusion on the source and an auxiliary
Levi inclusion on the ordered target, together with the two central
multipliers of [OrderedTranslatedRows](OrderedTranslatedRows.md), forward
norm compatibility, Galois stability and a geometric chamber upstairs at
each power. The chamber is Galois and conjugacy stable, and all geometric
transporters between included chamber points must belong to the Levi.

`Hit` tests the translate of an original strong auxiliary Levi row. It
must belong to the rational part of this chamber and its inclusion must
be geometrically conjugate to the fixed ambient lift. `same_class` shows
that two such translates at the same label belong to the same geometric
Levi class. Composing their geometric conjugacies gives a transporter
between the two images. The chamber puts this transporter in the Levi.
Equivariance and injectivity of the geometric inclusion finish the proof.

`Related` keeps the two coordinates of the translated matching pair in
the Levi and relates it to the ambient pair by `Datum.Along` from
[OrderedCalibration](OrderedCalibration.md). `Maps` describes the full
source permutation with these pairs, and the joint target permutation with
rational conjugacies upstairs. These definitions do not require an equality
of transfer factors.

## One choice across the two comparisons

`MeasuredRows.lift` takes a section of the surjective ambient row map once
for each ambient label. `Incidence` records a finite support and, for each
member, a specific Levi lift with the given label and a proof of `Hit`.
`incidence` constructs such data by selecting one lift from each nonempty
intersection at a fixed Weyl label and power and taking its packet label.
`support_nonempty` detects nonempty intersections exactly. The support is
empty or a singleton at each Weyl label. By `covers`, any other hit has a
translated target in the same geometric Levi class as that of the chosen
lift. Neither the row maps nor the map from Weyl labels to target cuts
need be injective.

`Incidence.Source` takes the disjoint union over Weyl labels. Each
`Incidence.Target` keeps one label and indexes the two target lists jointly.
This retains all occurrences inside each row and keeps distinct labels
separate. `coefficients` extends any family of nonzero units on these
indices by zero. Its support is definitionally the original finset,
and `coefficients_apply` recovers the supplied value there. No test
function or scalar enters the selection.

The within-label class calculation leaves open whether different labels
can contribute to the same ambient source slice. It also leaves the
comparison with the supported cosets and their measures to the chamber
argument on the local groups.
