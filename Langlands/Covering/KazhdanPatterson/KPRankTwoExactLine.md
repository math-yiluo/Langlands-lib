# A common spectral line and exact truncated pairings

`ExactPairings` records the two Weyl actions for each side of a pair of
standard expansions, equality of the two diagonal coefficients, equality
of the cross coefficients at the fixed parameter, and `ExactDiagonal` at
nonzero parameters. For each central Haar chart the radius threshold is
independent of both expansions.

`CompactPairings.exactPairings` uses `exists_exactDiagonal` for the positive
coroot direction. The compact estimates supply the Weyl labels and the
cancellation identities. `ExactLineData` places the resulting formula and
`LineBasis` on the same maximal compact, Levi charts, and real spectral
coordinate.

`exactLineData` repeats the construction of `rankOneLineData` while retaining
positive torus compatibility of the compact from `exists_truncationEstimate`.
The inducing basis comes from `cutoffAtCoroot` and the convolved families
come from `exists_convolvedFamily`. Extending the Levi chart of the basis
allows `TruncationEstimate.diagonal` to supply the compact estimates in
these coordinates. The compatibility retained from the construction makes
the upgrade to exact pairings possible. `exists_borelExactLineData` applies
this to the minimal standard parabolic of the general linear group of
degree two with its standard matrix representation.
