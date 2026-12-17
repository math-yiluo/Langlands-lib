# Changing one diagonal coefficient

`adjoinGramEntry c a` indexes a diagonal Hermitian form by `Option ι`,
putting the distinguished coefficient $a$ at `none` and the old coefficients
$c_i$ at `some i`. This indexing arises by deleting one index from a finite
basis. `IsMatrixAdjoint.reindex_diagonal` verifies that simultaneous
reindexing of the two matrix axes transports the adjoint relation.

`unitarySimilitudeInnerTwistCovolume_of_singleEntry` is a conditional
reduction of `UnitarySimilitudeInnerTwistCovolumeStatement`. Its hypothesis
compares two second-kind adjoints related by a Hermitian twist in **one**
matrix chart over a division algebra. Their diagonal forms have a common
nonempty part and distinguished coefficients $a,b$ that are symmetric units.

The proof uses `exists_matrixAdjoint` to obtain the division algebra and
the initial matrix chart. In matrix size one a nonzero entry is invertible,
so `AreTraceCompatible.covolume_eq_of_division` applies. In larger size the
proof diagonalizes the two Gram matrices separately. The charts can now
differ. `TraceCovolumeComparison.of_diagonal_entries` proceeds by induction
on a finite set containing all indices where the coefficients differ.
For each index, update the first form in its own chart and realize the update
by `IsMatrixAdjoint.exists_twist`. Moving the index to `none` permits the
single-entry hypothesis, and `TraceCovolumeComparison.trans_twist` composes
that comparison with the induction hypothesis. When all coefficients agree,
the two charts give an intertwining algebra equivalence and hence equal
quotient masses by `TraceCovolumeComparison.of_algEquiv`.
