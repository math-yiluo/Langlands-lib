# Detection of pairings by compact right averages

`CompactKernelPairingDetectionStatement` concerns a continuous function \(\phi\) and a
strongly measurable function \(\theta\) on a locally compact second-countable Hausdorff group
with its Borel measurable structure and an \(s\)-finite measure \(\mu\). Let \(B\) be a compact
subgroup with Haar probability measure \(\nu\). If one \(\mu\)-integrable function bounds
\(|\phi(gk)\theta(g)|\) for every \(g\) and \(k \in B\), then \(\phi\theta\) is
\(\mu\)-integrable. Its integral vanishes if \(\int \phi_a\theta\,d\mu=0\) for every
continuous weight \(a\) whose left translates span a finite-dimensional space, where
\(\phi_a(g)=\int_B a(k)\phi(gk)\,d\nu(k)\).

In `integral_mul_eq_zero_of_finiteWeightAverages`, the common majorant gives continuity of
\(k\mapsto \int\phi(gk)\theta(g)\,d\mu(g)\) by dominated convergence. Denote this function
by \(\Xi\). Fubini's theorem identifies the averaged pairing
with \(\int_B a\Xi\,d\nu\). The representative weights are closed under conjugation and dense in
the continuous functions on \(B\) by `dense_finiteWeights_of_compactGroup`. Continuity of the
pairing gives \(\int_B\overline{\Xi}\,\Xi\,d\nu=0\). Haar measure is positive on nonempty open
sets, so continuity gives \(\Xi(1)=0\), which is the original pairing.
