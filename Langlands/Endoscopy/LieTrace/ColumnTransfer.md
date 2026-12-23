# From weighted columns to matching tests

This is a linear and support argument for the local image problem of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.7, remark (8), pp. 91–92. It is formulated for [normalized Lie orbital integrals](../LieKernel/Comparison.md). An `OrbitalRows` family records a finite sequence of points and complex weights for each index. Arbitrarily many indices are allowed. In particular, an index can remember the choices of rational orbit representatives. The two vectors `values` and `column` use the same weighted sums with entries \(J(x,f)\) and \(\hat\imath(x,z)\), respectively.

`ColumnTransferStatement` uses three hypotheses.

* `HasColumnSpan` holds for each kernel. On every set of points whose rational orbits meet a common compact set, the simultaneous image of tests under \(J\) equals the algebraic span of the regular frequency columns. This is the individual group input suggested by [Howe finiteness and the Fourier density argument](ColumnSpan.md).
* `Compares` places every regular source column after summation in the linear span of the summed regular target columns. The linear combination can depend on the frequency and must work simultaneously on all rows.
* `AdmitsCutoffs` places the rows meeting any compact source support inside a set of indices \(s\) bounded on both sides up to rational conjugacy. On every target orbit occurring in a row, the indicator of a single clopen set has constant value \(1_s\) of that row.

The conclusion supplies, for each source test, one target test giving the same weighted values on the entire index set. The two indexwise sums can have different lengths, including zero. No convergence assertion is included here. The separate geometric and analytic hypotheses must be established to apply this criterion to endoscopy.
