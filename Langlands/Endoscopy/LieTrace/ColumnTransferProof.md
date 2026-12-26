# Proof of weighted matching from columns

`columnTransfer` proves [`ColumnTransferStatement`](ColumnTransfer.md) in `Langlands.Endoscopy.LieTrace.ColumnTransfer`. Besides the three hypotheses of the statement and the definition of `Kernel.J`, it uses the clopen cutoff `SchwartzBruhat.cutoffFun` of `Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition`, which multiplies a test by the indicator of a clopen set.

On the indices \(s\) selected by the cutoff condition, `combine` is the linear map from functions on all points occurring there to the finite weighted sums in each row. Mapping `HasColumnSpan` by this linear map gives `bounded_image`, since a linear image commutes with taking spans.

`matches_on` first extends the comparison from individual columns to their span. It then maps the resulting inclusion by restriction to \(s\). The two instances of `bounded_image` identify this inclusion with inclusion of the ranges of the two test maps. Thus for any source test there is one target test matching simultaneously on \(s\).

Take the compact source set to be the support of the given test. Multiply the target test by the indicator of the clopen set supplied by `AdmitsCutoffs`. For a row in \(s\), this leaves the test unchanged on each target orbit. The quotient integrands agree by evaluation on representatives, so `J_congr` gives the required equality. Outside \(s\), the source test vanishes on the source orbits and the new test vanishes on the target orbits. `J_zero` makes both sums zero. Both quotient arguments also handle the zero extension of \(J\) away from regular points.
