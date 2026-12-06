# Continuity of the Harris diagonal ambient integral at separated spectra

`HarrisDiagonalAmbientLimitStatement` concerns a sequence of diagonal real Harris
points converging at fixed multiplier. If the diagonal entries at each
archimedean place are pairwise distinct along the sequence and at its limit,
the orbit pullbacks of a Harris test function to the norm-one group have a
common compact support. Their integrals with respect to a fixed Haar measure
converge to the ambient integral at the limiting point.

The proof `harrisDiagonalAmbientLimit` evaluates diagonal matrix entries to make
the parameter sequence and its limit a compact set of injective tuples. At the
common multiplier, split-centre equivariance confines the nonzero values of the
test function to a fixed scalar translate of its compact support on the norm-one
slice. The compactness theorem for separated spectra gives a single compact set
of conjugators for these parameters and this target. The norm of the test
function is bounded on the target, so the resulting constant times the
indicator of the compact set of conjugators is an integrable majorant.
Continuity of the pullbacks and dominated convergence then give the claimed
limit.

This is the regular ambient integration step in the reduction of the elliptic
limit formula to diagonal points. Its compactness hypothesis requires separated
eigenvalues at the limit.
