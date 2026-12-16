# Local regular shifts of the translated block sum

`HasRegularBlockStrip` allows a general direction of motion of the interval
centres. It requires oriented pairs of equal ranks, zero residual pole orders,
polynomial growth on the auxiliary discs after clearing, coefficient sign
reversal on aligned equalities, and holomorphic clearing of the translated
sums for smooth compactly supported profiles. If the individual coefficients
are holomorphic on a neighbourhood of the strip and polynomially bounded
along it, `of_holomorphic` uses an empty set of pairs. The required auxiliary
discs then have radius zero.

`blockEntryAt` is the grouped entry at a real displacement on the line.
For a unit direction and matching ranks, `HasRegularBlockStrip.entry_eq`
uses `slotTerm_aligned_cancellation` and `HasClearedDiscGrowth.stripBounds`
to apply `HasAlignedStripBounds.integral_eq`. The sum over the permutation
slots agrees with the block sum. The hypotheses restrict to smaller strips,
so the same equality holds between any two displacements in the strip.

`blockEntryAt_eq_of_locally_regular` allows separate regular strips around
each point of a closed segment. They can have different aligned pairs,
integer reference heights, bounds and open domains. The entry is locally
constant on the segment by the preceding equality. Connectedness of the
segment yields equality of the endpoint entries.
