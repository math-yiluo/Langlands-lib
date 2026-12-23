# Assigning paired torus coordinates to prescribed bands

`Langlands.Endoscopy.ClassicalTits.SignedChamberStatement` concerns a
combinatorial step in comparing principal chambers under twisted transfer.
Xu's *On the cuspidal support of discrete series for \(p\)-adic quasisplit
Sp(N) and SO(N)*, Appendix C, uses corresponding central translations.
The statement here isolates the assignment of torus entries to the weights
of a translation. It is an internal finite consequence of reversal symmetry.

For a non-linear classical kind of rank \(n\), pair coordinates by reversal.
In `ChamberBands`, each position has a prescribed integer weight, and each
torus entry belongs to at most one band indexed by an integer. Reversal
negates both weights and band indices. A fixed coordinate belongs to the
zero band. The intended example assigns weights by Levi blocks and tests
entries by the growth of their powers. The hypotheses allow gaps between
bands.

`Admits` means a permutation can place an entry in the required band at
each position. `Fits` tests a specified signed permutation of the pairs,
using its row map from `TitsMatrix`. The statement asserts that existence
of an arbitrary assignment is equivalent to existence of a signed one.
If a left position has weight zero, one can change the parity of the number
of flips while retaining an assignment. If all left weights are positive,
all fitting signed permutations have the same number of flips.

Finally, for two such systems of the same rank, agreement of weights and
band tests at every left coordinate implies agreement of `Admits` and
agreement of `Fits` for each signed permutation. This includes the case
where only one system has an unpaired middle coordinate. Realization of
the permutations by group elements and the choice of connected orthogonal
component require separate arguments.
