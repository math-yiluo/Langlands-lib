# Trace mass and special unitary residue counts

A completed Hermitian order chart expresses the trace Haar mass of the full
order intersection in the norm-multiplier kernel as a normalized group order
at almost every place.

`CompletedHermitianOrderChart.normalizedResidueOrder` uses the size of the
base residue field and exponent $[F : \mathbb Q](n^2-1)$, where $F$ is the
fixed field in the centre and $n$ is the matrix size.
`eventually_measure_localKernelOrderLevel_one` gives a chart for each good
place whose normalized count equals the mass for every local trace box pair.
It concerns the first kernel in the pair.

The proof intersects the cofinite conclusions of
`eventually_completedHermitianOrderChart` and
`eventually_measure_localKernelOrderLevel_primePower` with integrality of
$1/2$. The determinant criterion in the chart identifies the kernel, so
`measure_completedHermitianOrderLevel_one` recovers the full mass from the
deep levels. `finrank_rationalSpecialUnitaryLie` supplies the exponent.
