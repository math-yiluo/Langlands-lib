# Regular lifts on the support neighborhoods of weighted germs

`TraceGermLiftsStatement` supplies the ordinary and stable `HasGermLifts` conditions in the weighted comparison of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.8–9. It adapts the lifting argument of II.2.2, pp. 261–262, to the ordinary germ comparisons of Arthur, *A stable trace formula III*, §3. In particular it uses strong regularity in a specified ambient group and the filter `nearClasses` on geometric distributions.

At a finite place of a number field take local test data, rational Levi embeddings, convergent coherent measures and representatives for stable summation. Use the trace parameter $p$ of a family of matrix representations trivial on the prescribed center. Write $A$ for the ordinary orbital quotient, $s$ for `stableCoefficients`, $R$ for the ambient strongly regular locus, $D$ for the span of evaluations there and $D_s$ for the span of stable rows there. Then $D_s\subseteq D\cap\mathrm{stableDual}(A,s)$.

Fix a compact set $C$ of trace parameters. The projection `shalikaProjection` is a `ShalikaRepresentative` at $C$. Its range annihilates tests vanishing near $C$, and it agrees on each test with the original distribution sufficiently near $C$. Here a neighborhood contains all finite sums of distributions supported at fibers over some neighborhood of $C$.

Assume the quotient of ordinary tests by tests vanishing near $C$ is finite dimensional. For **any** Shalika representative $g$ and any neighborhood in this sense,

* every $\tau\in\mathrm{supportedOn}(A,p,C)$ has a lift $\gamma\in D$ in the neighborhood with $g\gamma=\tau$,
* if $\tau$ also belongs to the stable dual then it has such a lift in $D_s$.

This includes finite sets of parameters. The assertion uses trace fibers throughout. It makes no assertion of separation by those traces or of finite dimensionality for general compact sets.
