# The compact-picture trace in Levi and nilradical coordinates

`ParabolicPair.inducedCompactPictureTraceIntegrand` is the pointwise fibre
trace of the diagonal compact-picture kernel integrand. For
\(k\in K\), \(z\in MA\cap{}^{0}G\), and \(n\in N\), it is

\[
f(kznk^{-1})\,e^{(\nu+\rho)(H(z))}\operatorname{tr}\delta(m(z)).
\]

The inducing representation factors through the Levi coordinate, so its
trace factor is independent of \(n\). The test support enlarged on both
sides by \(K\) is compact. Its intersection with the closed inducing slice
pulls back under the multiplication homeomorphism to a compact set of
Levi and nilradical coordinates containing the support uniformly in \(k\).
Continuity and compact support give absolute integrability for the product
of the three measures.

The finite-dimensional fibre trace is a continuous linear functional,
computed as a finite sum of matrix coefficients in an orthonormal basis.
It commutes with the Bochner integral defining the diagonal kernel.
Fubini then separates the Levi and nilradical integrals. The diagonal
trace theorem gives the trace of the integrated smooth slice test as
the iterated integral over \(K\), \(MA\cap{}^{0}G\), and \(N\), multiplied
by the Haar scalar from the compact-picture formula.
`exists_pos_map_and_hasTraceOn_inducedCompactPictureTraceIntegrand` gives
this scalar together with its forward Haar pushforward identity.
