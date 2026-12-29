# Continuity of twisted trace integrals

This is a derived step toward continuity of the forward transform in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.4, p. 433. It treats a single trace on the smooth test space, before quotienting by orbital integrals.

For a real reductive group $G$ and a twisted space $X$, choose $\delta\in X$. The equivalence `OmegaRepresentation.fromChart` sends a group test $f$ to the test on $X$ whose value at $g\delta$ is $f(g)$. Every other chart reads this test as a right translate of $f$, so the condition of smooth compact support in all charts holds.

`chartStage R K` consists of the group tests with support in the compact set $K$. It has the uniformity `chartUniform` of uniform convergence of all invariant derivatives on compact sets, including the order zero derivative. `chartTopology` on the full group test space is the locally convex inductive limit topology from `GeometricTransfer.ArchTest.source`.

`OmegaTraceContinuityStatement` asserts the following facts.

* Each stage with this uniformity is a uniform additive group and a Baire space, with continuous complex scalar multiplication.
* Suppose $\pi$ is a Hilbert space $\chi$-representation on $X$, $\mu$ is Haar measure on $G$, and $D$ is complex linear on the twisted tests. If $D$ gives the trace of the twisted integrated operator in the chosen chart for every test, then $D\circ\mathrm{fromChart}_\delta$ is continuous in `chartTopology`.

The trace hypothesis includes trace class for every test. The continuity assertion is for any chart satisfying this hypothesis and does not require a uniform multiplicity estimate. The underlying argument uses the Baire property of each stage and absolute summability of diagonal coefficients.
