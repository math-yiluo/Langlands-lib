# Absolute lines crossed by a relative Weyl element

The finite set `crossedLines` consists of the positive absolute coroots
\(\alpha\) with \(-p\alpha\) positive. It depends only on the classical
kind and signed Weyl element. It lets two gradings of the same Weyl step
compare their sums without choosing corresponding orderings.

## Coarse directions

Consider a relative grading for the weight path of a standard source
Levi \(L\), with \(p\) relative to \(L\) and the next Levi.
`RelativeGrading.mem_crossedLines` tests a positive coroot by asking
whether its restriction is an initial positive weight and its direction
crosses from the initial to the middle label.

Indeed, a positive coroot with zero restriction belongs to the Levi
system and stays positive under \(p\). For nonzero restriction the
transport evaluation shows that the transported weight is nonzero as
well. Thus the sign of \(p\alpha\) is detected by membership of the
transported weight in the middle positive set. Disjointness from its
negative and the grading's sign rules give the test.

When the crossing set is \(\{\delta\}\), `crossedLines_fibre` identifies
this test with restriction into the fibre of \(\delta\).
`diagonalTrace_crossed` then groups the crossed lines by restriction,
identifies each group with `ClassicalPinned.lines` and distributes the
degree factor across the sum. This keeps the contribution of every
absolute line in a coarse weight.

## Fine directions

For a pinned path, `LineIndex` chooses a positive coroot for each
direction in a specified set. `exists_lineIndex` uses positive direction
coverage under the matrix entry hypothesis `RootModel.EvenEntries`.
When the split centre is the whole lattice, ray injectivity on positive
weights and injectivity of restriction give `lineIndex_unique`.

If the specified set is the first crossing set of the fine path,
`sum_crossedLines` reindexes an arbitrary sum over crossed lines by
that set. The crossing test proves membership in both directions.
Reading off the direction proves injectivity of the index, and
uniqueness gives surjectivity.
