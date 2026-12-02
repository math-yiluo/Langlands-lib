# The split-kernel integral with compact open covering subgroups

Let \(r:G\to L\) have a continuous homomorphic section into a closed subgroup \(H\)
of a locally compact Hausdorff nonarchimedean group \(G\). Write \(N=\ker r\) and
\(I=H\cap N\). For a smooth complex representation of \(H\),
`splitKernelCompactCoverEquiv` identifies the \(N\)-coinvariants of its compact
induction, with \(L\) acting through the section, with the \(I\)-coinvariant
coefficient representation twisted by `splitKernelHaarRatio`.

This specializes `splitKernelCompactEquivariantEquiv` under the hypothesis that
every element of \(N\) lies in a compact open subgroup of \(N\).
`Haar.compactOpenCoverUnimodularity` supplies right invariance of Haar measures on
\(N\) and its closed subgroup \(I\). `QuotientIntegration.compatibleMeasureExists`
then supplies a compatible regular quotient measure on \(I\backslash N\).
`compactOpenSubgroupBasis` provides the neighbourhood basis required by the
integral equivalence. The chosen measures instantiate the existing equivalence
of representations with its stated Haar-ratio twist.
