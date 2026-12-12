# The global trace of the packaged Frobenius correspondence

`PackageGlobalComparisonStatement` gives the three global clauses of
`FrobeniusCorrespondencePackageStatement` for the coefficient system on the
geometric fibre. The packaged correspondence has the fixed rational points
of the geometric twist. Its exceptional leg uses the mate of the Galois
trace of the torsor. Its global operator intertwines degreewise with
the scalar extension of the λ-adic operator, and its categorical trace is
the scalar image of a finite alternating sum of λ-adic traces.

`packageGlobalComparison` uses `packageFixedPointsEquiv` for the fixed
points. The two maps in the twisted second leg are proper because their
composites with the proper structural map are proper, using the finiteness
of the first leg. This gives the hypotheses of `packageCohomologyComparison`.
The proof then applies `categoricalTrace_eq_lambdaTrace_range` using the
degreewise intertwining isomorphisms, the finite dimensions and vanishing
bound of the λ-adic cohomology, and vanishing of the negative point grades.
The identity is thus a consequence of the cohomology comparisons and the
shift decomposition on a separably closed point.
