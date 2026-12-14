# Compatible product normalizations for the Hermitian frame kernel

`IsFrameProductNormalization` records the real change of variables, the product decomposition of the Haar measure on frames, and the product decomposition of the adelic row measure in level coordinates.

`exists_frameProductNormalization` starts with arbitrary additive Haar measures on the real algebra and its skew subspace. The real chart supplies the measures on the unit group and the real levels. For each of the two product decompositions, Haar uniqueness yields a positive scalar, which is absorbed into the finite factor. For the level measure the argument first transports the row measure along the inverse of `joinRow`.

`IsFrameProductNormalization.kernelLimit` assumes continuous finite fiber densities, a unit coefficient, an involution of the second kind, the division property, and the Fourier box condition for a lattice. It gives the kernel limit on all continuous compactly supported tests with a common nonnegative weight. The proof combines `unitChartKernelLimit_of_finite` with the extension theorem of `HermitianUnitChart`, using the full measure of the unit chart for the proposed sum of fiber measures.
