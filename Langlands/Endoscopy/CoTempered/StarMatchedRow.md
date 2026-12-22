# Matching the Jacquet operators to the assigned packet rows

The induction for the scalar equation in Atobe–Gan–Ichino–Kaletha–Mínguez–
Shin, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §§7.2–7.5 (pp. 122–133), compares the
inducing packet with its tempered source. In good type it also uses the
ambient packet. `StarMatchedRowStatement` constructs these comparisons
on a single bounded Jacquet table.

The assertion uses the implications listed in `StarRowLemmas` and the
Jacquet criterion. On the original system assume the tempered input,
[the pairing bijections](StarJacquetTable.md) and [the spectral comparison](StarSpectral.md)
in range. `StarRowModels` uses an assigned Aubert family with surjective
duality on every group, Weil labels covering the classes of the common
field, packet coordinates, closure under exchanging the special linear
factors and agreement with the component maps.

Use auxiliary labels equivalent to the Weil classes of the field. For each
marked case in the restricted system with surjective basis, the conclusion
first provides `StarRowLabels`. These identify the tempered blocks and
the ordinary segment classes in the given coordinates, including the
marked label. They are fixed before the Jacquet operators are specified.

Given `StarTableData` on those labels, `StarMatchedRow` includes the table
with the given operators, its previous derivative property, and preservation
of good parity on tempered keys with the same irreducible label. It
identifies the inducing swap with the assigned source row and its dual
model with the given inducing model. Its permutation acts inversely by the
assigned duality. In good type it also identifies the ambient comparison
with the assigned ambient row. Existence of `StarTableData` and the
additional comparisons of the individual induction branches are separate
questions.
