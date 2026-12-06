# Cayley coordinates for the chart unipotent subgroup

For a chart \(c\), restrict the transported involution \(\theta\) to the
strictly upper triangular part of the chart's matrix product. The skew
matrices satisfy \(\theta(X)=-X\). `ChartUnipotentCayleyStatement` gives
a homeomorphism from these matrices to the unipotent subgroup
`chartUnipotent c`, with their respective subspace topologies.

In matrix coordinates the forward map is \(X\mapsto 1+F_{1/2}(X)\)
and the inverse is \(u\mapsto F_{-1/2}(u-1)\), where \(F_r\) is
the finite series in `UpperMatrixCayleyStatement`. The inversion law for
that series gives the two inverse polynomials. Compatibility of the series
with the involution identifies the skew condition on the matrix with the
isometry condition on its Cayley image. The Cayley relation here uses
multiplier one, as in `KottwitzCayleyGroupLaw`.
