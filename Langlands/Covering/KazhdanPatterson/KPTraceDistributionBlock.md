# A finite product on the corrected covering spectrum

The finite compression of a covering tensor may use more places than the set $V$ at which the comparison tests vary. This module combines the two calculations of `KPTraceLocalDistribution` into one product, in the form used by `exists_kpSummandCompressionScale` for the spectral comparison of Flicker and Kazhdan (1986, §20).

`TraceChart` records a locally compact totally disconnected second countable Hausdorff group with Borel Haar measure and a topological group identification with the local factor of the restricted product. For a finite list of distinct places with such charts, `DistributionBlock` requires a `LocalDistribution` at each place whose values multiply to the prescribed number. `DistributionBlock.models` extracts the families of representations and Schwartz–Bruhat tests simultaneously.

Given `CorrectedPlaces`, `exists_distributionBlock` works for any finite $T$ containing the exceptional set of the correction. Fix the selected local topologies and Haar measures, positive test scales, and covering central Haar measures. Assume the original identifications at the selected places are homeomorphisms. The theorem supplies charts on a finite block containing $T$ and a nonzero scalar $a$. For every finite invariant quotient measure and summand in `traceIndex`, a tensor with the selected tests and prescribed corrected units has distribution product

$$
a\prod_{z\in V}\operatorname{kpIsotypicCharacter}_z(X)(f_z).
$$

Here $f_z$ are the original tests before projection and scaling. The charts and $a$ are independent of the summand and the tests. At selected places the proof uses `selectedDistribution` with the specified local measures. Elsewhere `unitDistribution` supplies a nonzero value for the corrected coordinate and a choice of Haar measure. The proof indexes $T$ by a finite ordinal, multiplies the local scales, then restricts the remaining product to $V$ because all factors outside $V$ are one.
