# Characterization of the regular Fourier kernel

For the [rational Lie algebra and orbital integral](Comparison.md), `Kernel.IsKernel P` gives the analytic conditions on the coefficient function $\widehat i$ in characteristic zero. The predicate can be formed without assuming characteristic zero. It includes connected reductivity. Its clauses are conditions to be proved in any construction of a kernel. They contain no relation between different groups.

## Cartans and measures

At a regular semisimple $X$, write $T_X$ for the stabilizer in $G(F)$ and $\mathfrak t_X=\ker(\operatorname{ad}X)$ for `Cartan G X`. We index the Cartans by regular elements. `Cartans G` is a finite family of such elements whose stabilizers meet each rational conjugacy class of regular stabilizers exactly once. The index `weylOrder` is $|N_{G(F)}(T_X)/T_X|$. Its positivity excludes an infinite quotient, whose `Nat.card` would be zero. In this description the subgroups are groups of rational points. Over a local field of characteristic zero a maximal torus is determined by those points, and its Lie algebra has regular points by avoidance of the finitely many geometric root hyperplanes.

`CoherentMeasures` expresses transport of $dt_X$ for every rational conjugation of stabilizers by comparing their images in $G(F)$. The identity conjugation includes independence of $X$ on a fixed torus. The quotient measure in `P.J` is defined relative to $dg$ and this $dt_X$.

Use $dY$ for `P.dx` and $dZ$ for `P.dZ X`, the self-dual measures for the ambient and restricted pairings. `Kernel.Normalization` uses positive real factors $a$ and $b(X)$ for which the exponential locally identifies $a\,dY$ with $dg$ and $b(X)\,dZ$ with $dt_X$. The graph `Weighted.IsLieExponential` tests the matrix exponential in each algebraic representation. `AmbientExponential` and `CartanExponential` ask for uniqueness over some open neighborhood of zero and equality of masses on all smaller open neighborhoods of zero. The Cartan condition specializes definitionally to `Nonstandard.ExponentialMeasures`. There is no requirement that $a$ or $b(X)$ be one. Only regular arguments of $b$ have a normalization requirement.

## Integral identities

Write $\delta(Z)=|D^{\mathfrak g}(Z)|_F^{1/2}$ on the regular set. `Kernel.Converges` asks for absolute convergence on every regular orbit for every test. `Kernel.WeylSum` requires absolute integrability on each Cartan in addition to the stated sum formula. For all normalizations and all Cartan families, `Kernel.WeylIntegration` asks for

$$
\int f(Y)\,dY = \sum_T |W(G,T)|^{-1}\int_{\mathfrak t(F)}
 \frac{b(Z)}{a}\,\delta(Z) J(Z,f)\,dZ.
$$

Indeed, in exponential measures the Weyl formula uses $a\,dY$ on the left and $b(Z)\,dZ$ on the right. Its Jacobian is $\delta(Z)^2$, and one factor of $\delta(Z)$ is in $J$. Inverting the remaining coefficient gives the ambient density in `Kernel.density`. For each regular $X$, `Kernel.Represents` and `Kernel.Expansion` respectively require the two absolutely convergent formulas

$$
\begin{aligned}
J(X,\widehat f)&=\int f(Z)\frac{a}{b(Z)\delta(Z)}\widehat i(X,Z)\,dZ_{\mathfrak g},\\
J(X,\widehat f)&=\sum_T |W(G,T)|^{-1}\int_{\mathfrak t(F)} J(Z,f)\widehat i(X,Z)\,dZ.
\end{aligned}
$$

The first integral uses the ambient self-dual measure. Both $J$ and $\widehat i$ are extended by zero at nonregular arguments. The two equalities are separate requirements since using Weyl integration against a locally integrable density requires an extension beyond tests. `Kernel.IsKernel` also requires existence of the normalization and of a Cartan family, the additive Haar property for the Cartan measures, joint local constancy at every regular pair, and invariance under independent rational conjugation in both arguments. Thus the coefficients in the pointwise sums have specified representatives.

## Matching Cartans

`CompatibleAt P Q x y e` checks regularity and compares the forms and exponential Lie measures along the specified linear equivalence $e$. The Lie measures in this clause come from the actual torus measures. In ordinary endoscopy the relevant identifications must be specified separately for the inner twisting and for the quasi-split group and endoscopic group. In particular the image relation on the original group alone need not see every required identification.

For the nonstandard comparison, `NonstandardCompatible T P Q` asks for two analytic kernels and, for each regular toral parameter and each pair of realizations, a compatible equivalence satisfying `LeviTriple.IdentifiesCentralizers`. Its conjugators must identify the points and carry all centralizer directions by the same toral map. This is the measure comparison in [nonstandard transfer](../Nonstandard/TripleTransfer.md) with the additional isometry for Fourier analysis. Neither comparison identity is assumed here.

## Sources

* J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), I.5–I.7, pp. 45–46, in particular I.6(2) for exponential measures and the Weyl Jacobian. The factors $b/a$ and $a/b$ above convert to independently chosen measures.
* J.-L. Waldspurger, *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154 for the self-dual measures, independent torus measures and normalized kernel expansion, and §2.5, p. 162 for torus compatibility.
* J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue* (2006 manuscript), §1.7, pp. 13–15 and §3.10, p. 39 for the nonstandard correspondence and measure convention.
