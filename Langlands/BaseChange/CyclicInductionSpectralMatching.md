# Spectral criterion for cyclic induction matching

`CyclicInductionSpectralMatching` concerns a cyclic extension of characteristic
zero nonarchimedean local fields with a chosen generator, norm-kernel character,
basis and sign eigenvector. Let $\varphi$ on $\mathrm{GL}_{md}(F)$ and $f$ on
$\mathrm{GL}_m(E)$ be Schwartz–Bruhat tests. Assume matching at every point
with regular semisimple restriction outside the regular elliptic locus of
determinant order zero. Also suppose that for each irreducible square-integrable
$\tau$ one can choose an irreducible kappa lift $(\pi,A,c)$ with
$\mathrm{tr}(\pi(\varphi)A)=c\,\mathrm{tr}(\tau(f))$ in the given Haar measures.
Then the two tests match at every point with regular semisimple restriction.

This internal criterion is proved by `cyclicInductionSpectralMatching`. At a
remaining elliptic point, use `cyclicInductionTransferApproximation` to express
the difference of orbital integrals as an ordinary orbital integral of a regular
test from a sequence. The orbital integrals in the sequence vanish off the
specified elliptic locus by the matching hypothesis on each cutoff and by
vanishing outside the cutoff. The trace hypothesis gives convergence to zero
for each discrete series after dividing by its nonzero lift constant. Once a
cutoff contains the point, all subsequent orbital integrals agree throughout
that open cutoff, since each computes the same discrepancy with compatible
centralizer measures. `cyclicInductionRegularStabilization` now gives zero at
the point for every allowed choice of quotient measures.
