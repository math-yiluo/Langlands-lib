# A regular split-division test with nonzero twisted trace

Let \(F\) be a non-archimedean local field of characteristic zero and \(D\) a central division algebra over \(F\) with its module topology. The units \(D^\times\) are assumed to be a Hausdorff, locally compact, totally disconnected and second-countable topological group. The Library proves these properties in `units_isTopologicalGroup`, `units_t2Space`, `units_locallyCompactSpace`, `units_totallyDisconnectedSpace` and `DivisionWeylTorus.units_secondCountableTopology`. Here they are hypotheses. \(D^\times\) carries its Borel σ-algebra and a Haar measure \(\mu\), and \(\rho\) is an admissible representation of \(D^\times\).

`SplitDivisionExceptionalTests` packages two locally constant compactly supported tests \(\varphi_0,\varphi_1\) on \(D^\times\) with three properties:

- \(xy\) is regular whenever \(\varphi_0(x)\varphi_1(y)\neq 0\).
- Their convolution is supported on regular elements.
- The character distribution of \(\rho\) is nonzero on their convolution.

`splitDivisionExceptionalTests_nonempty` constructs such tests for every irreducible admissible \(\rho\). The representation is finite-dimensional, so its kernel is open. Density of regular units gives a regular element \(g\) in the kernel. On a sufficiently small compact open neighbourhood \(W\) of \(g\) inside the regular set, the character is the constant \(\operatorname{tr}\rho(g)=\dim\rho\). The characteristic function of \(W\) therefore has character value \(\dim\rho\cdot\mu(W)\neq 0\). It is right invariant under some compact open subgroup \(K\). Convolution on the right with the normalized indicator of \(K\) fixes it, which gives the second factor. Wherever the product of the two factors is nonzero, \(y\in K\), and right invariance puts \(xy\) in \(W\), so \(xy\) is regular.

`SplitDivisionExceptionalTests.twistedDistribution_ne_zero` applies `cyclicExternalTensorTrace`. The twisted distribution of the external tensor square of \(\rho\), with the exchange of the two tensor factors, evaluated at \(\varphi_0\otimes\varphi_1\), equals the character of \(\rho\) at \(\varphi_0*\varphi_1\). It is therefore nonzero. `SplitDivisionExceptionalTests.conjugate_apply_eq_zero_of_not_regular` records that the convolution vanishes on every conjugate of a nonregular element.

These are the tests at a split place of the exceptional set in Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), §4.4, registered as `clozel-1991-selfdual-galois`. There the twisted test is \(\varphi_v=\varphi_{w'}\otimes\varphi_{w''}\) and the matching test is \(f_v=\varphi_{w'}*\varphi_{w''}\) (end of printed p. 128). The proof of Proposition 4.11, before (4.17) on printed p. 129, requires regular support.
