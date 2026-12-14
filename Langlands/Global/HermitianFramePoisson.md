# Poisson summation on Hermitian triples

Given a rational basis of the space of triples, `frameHaar` transports the additive Haar measure `rectangleMeasure` on the adelic row space by the inverse of `frameRow`. The subgroup of rational triples corresponds to `rowLattice` by `frameRow_lattice`. Pulling back `rowDomain` therefore gives `frameDomain`, a fundamental domain of mass one.

`frameRowTest` expresses a test function in row coordinates. This preserves integrability, and the periodization estimate in `EqualAnalyticPoisson` gives absolute summability over any translate of the rational subgroup for row-dominated tests.

For a simple algebra and an invertible symmetric coefficient, `frameRowTest_fourier` identifies Fourier integrals at rational frequencies by change of variables. `frameFrequencyIndex` uses the polar dual coordinates, while `frameRowIndex` uses the original basis coordinates. Both maps are bijective. Reindexing the two sides of the row Poisson theorem `hasSum_poisson` gives `hasSum_framePoisson` for tests whose row expression belongs to the Schwartz–Bruhat space.
