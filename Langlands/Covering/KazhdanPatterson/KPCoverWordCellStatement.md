# Covering word periods and the complementary cell integral

`KPCoverWordCellStatement` concerns the twist-zero rank-two cover over a
number field, of any positive degree $n$ with the specified roots of unity.
Use the right-invariant finite quotient measure $ν$, a split Haar measure
$α$, and a measure $β$ projecting to the canonical norm-one Haar measure
as in `ProjectionMeasure`. Fix a `CoverPeriodModel` of finite volume,
a family of `PeriodCells` on its quotient, and measurable compact windows
$D(i)$ on the ordinary norm-one quotient with omitted volume tending to
zero. The covering windows are their inverse images by the period projection.

Let $d$ separate the split centre coordinate from the quotient by that
centre. The Haar comparison factor $c$ of the transport of $α\times β$
by $d^{-1}$ relative to the full covering Haar measure is positive.
For a continuous compactly supported anti-genuine kernel $k$ factoring
into an infinite function and a finite tensor as in
`KPLabelConvolutionWordStatement`, there is a bounded operator
$J=(c/n) I(k)$, where $I$ denotes `kpTraceCoverIntegral` for $ν$.
The selected finite factors have inverse central covariance. All places
outside the selected set are tame.

Suppose $J$ precomposed with the orthogonal projection onto the genuine
discrete spectrum is trace class. Take arbitrary outside Haar measures,
compact open subgroups and triples of tests in their Hecke corners.
For a word in the tests and their adjoints, write $T$ for its operator
times $J$ and $k'$ for the kernel with the word inserted. The covering
period of `kpTraceNormalizedSplit d α n k'` over $D(i)$ minus
`cellRemainder` of $T$ over the same window tends to the trace of $T$
precomposed with the genuine discrete projection. The remainder uses
the orthogonal complement of that projection.

This formula combines the action of inserted words on full convolutions
with `kpTraceSplitOperator.full` and `CoverPeriodModel.cellRemainder_tendsto`.
It keeps the split normalization independent of the outside measures and
of the word, so it applies to the measure choices in a mixed Hecke moment.
