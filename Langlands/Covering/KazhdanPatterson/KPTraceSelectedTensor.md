# Trace isolation for two distinguished places

`KPTraceCoverData.SelectedTensor` describes two families of local factors
for use in the spectral comparison of Flicker–Kazhdan, §20. On a finite set
$S_0$ of finite places it asks for `SelectedTest`, with the supercuspidal
flag at $v_0$ and the elliptic flag at $v_1$, both in $S_0$. At the remaining
finite places it requires `TameOutside`. The infinite factors must satisfy
`LocalTest`, matching of their central averages with compatible signs,
linear smoothness and a convolution factorization on the cover.

`SelectedTensor.assemble` proves `MatchingAt`, `kpTraceLinearRegularity` and
`CoverRegularity`. It takes the union of $S_0$ and the infinite places as
the set of exceptional factors for the restricted tensor product. Local
constancy at the remaining places follows from that of the two unit tests.
The place $v_0$ provides supercuspidality on both groups, while $v_1$
provides both the required elliptic support and exceptional orbital vanishing.

`RealizesTensor.isolateSelected` assumes spherical orbital transfer in rank
at least two. Given a tensor realization, cutoffs, the specified Haar and
quotient measures, outside uniformizers and a decomposition of the discrete
part into orthogonal irreducibles, it constructs trace class operators for
the two cutoff averages. The covering compression traces on the prescribed
Satake fibre with the prescribed central character sum to the linear
cuspidal class weight. The proof uses `RealizesTensor.matchingWords` on the
assembled factors and applies `RealizesTensor.isolate` to the resulting
ordered word comparisons. This equality concerns operator compressions.
Expressing their weights as products of local character values requires
further spectral information.
