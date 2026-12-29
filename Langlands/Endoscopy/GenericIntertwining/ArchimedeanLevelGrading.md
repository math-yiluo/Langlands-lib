# Spectral arguments from the classical split centre

Take a finite complex combination \(z=\sum_y z_y y\) of integral
cocharacters of the split centre of \(L\). `weightShift z` is the
additive function on weights sending \(\beta\) to
\(\sum_y z_y\beta(y)\). The analytic parameter `SplitMatrices.twist`
is the same combination of the trace twists of the diagonal matrices
\(H_y\), normalized by `diagonalScale` for an absolute value exponent
\(e\). Its evaluation on \(H_x\) is \(e\sum_y z_y(x\cdot y)\), by
`SplitMatrices.traceTwist_eval` and symmetry of the dot product.

`RootModel.levelGrading` uses the hypotheses of `RootModel.rays` in
`ArchimedeanRootTransport`. These include a classical root model at the
source, prescribed levels at the next two pairs, a realized weight path
between standard Levis and compact lifts acting on the centres by the
two specified signed permutations. The degree of each weight comes
from the source level. The evaluation scales are `RootSpectrum.traceScale`
for the same `diagonalScale` used in the analytic parameter.

`RootModel.levelGrading_axis` proves that the degree times the analytic
parameter on the axis of \(\beta\) is exactly `weightShift z β` for
every weight in the signed support of the path. It sums
`ReadsRoots.levelDegree_axis` over the cocharacters. This also applies
in any transported chamber by cancellation of the split equivalence and
its inverse (`levelGrading_axisAt`). The formula holds for every choice
of Weil blocks and makes no claim that the finite combinations used here
parametrize the entire complex dual.
