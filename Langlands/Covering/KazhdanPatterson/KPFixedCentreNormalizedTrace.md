# A common scale from product integrals to central tests

`KPTraceCentralTest.normalized` replaces the compact function of a reference test by the normalized split average of a compactly supported continuous function $k$ on the unsplit group. It retains the central character, central measure and cutoff.

Fix the splitting, Haar measures, reference test, nonzero normalization constant, and a continuous open homomorphism $\beta$ from the integration coordinates to the unsplit group with finite kernel. Under the discreteness and measure assumptions in `exists_kpNormalizedTraceScale`, there is a nonzero complex scalar $d$ common to the tests and representations below.

Take a continuous action on a Hilbert space with the reference central character. Assume $k$ vanishes outside the image of $\beta$ and that the full central average of the normalized representative satisfies `HasKPTestProduct` for the local factors $f$. If the product integral with weight $k\circ\beta$ acting through the second coordinate is trace class with trace $a$, then `HasKPTraceValue` holds for $f$ with value $da$.

The proof uses `exists_kpOpenRangeHaar` to fix a Haar measure on the unsplit group, then chooses `kpSplitActionScale` before introducing the representation and test. `integral_normalizedSplit` identifies the vector integrals of the cutoff operator with the scaled product integrals. `HasKPBlockTrace.smul` gives trace class and the trace. The result only compares tests with fixed coordinate and measure data.
