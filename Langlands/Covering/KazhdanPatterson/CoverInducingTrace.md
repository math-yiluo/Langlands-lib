# Evaluating the inducing distribution on disjoint open sets

`CoverInduced.trace_inflation` concerns a closed semidirect triple with continuous projection \(\pi:P\to M\). Suppose the admissible inducing action is \(\rho(p)=\delta(p)\tau(\pi p)\) for an admissible Levi action and a locally constant scalar. If the Levi distribution has constant density \(a\) on an open region and the nonzero values of \(f\) project into that region, then
\[
 \Theta_{\rho,\nu}(f)=a\int_P \delta(p)f(p)\,d\nu(p).
\]
In fact the lemma only needs the distribution identity for tests supported in the specified set.

Take the Haar measure in semidirect coordinates \((m,u)\mapsto mu\) provided by `coordinates_isHaarMeasure`. Pull back \(\delta f\) and integrate in the radical variable by `partialIntegral`. This gives a Levi test supported in the required set. Fubini after evaluation against arbitrary linear functionals identifies the two integrated operators, and hence their finite-rank traces. A second use of Fubini gives the integral of the Levi test. `trace_scale` and uniqueness of Haar measure pass the calculation to the given parabolic measure. The same scalar occurs on both sides.

`trace_windows` applies this identity inside `trace_induced`. For each compact variable \(k\), the nonzero set of \(p\mapsto f(k^{-1}pk)\) lies in a finite union of disjoint open sets \(Q_j\). Within \(Q_j\) its projection lies in the Levi region carrying \(a_j\). Multiplication by each indicator gives a test function by `indicator_mem_schwartzBruhat`, using the union of the other opens as the complementary region. Linearity and the preceding calculation give the sum over \(j\) of \(a_j\) times the compact integral of `twistedOrbitalKernel` with identity twist, domain \(Q_j\) and real factor \(\delta\). Continuity from bi-invariance justifies the finite sum under the compact integral.
