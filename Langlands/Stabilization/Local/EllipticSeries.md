# Joint spectral summability from elliptic test estimates

`EllipticSeries.Statement` gives a sufficient criterion for summing compact
pieces in the Levi term of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.2, pp. 1228 and 1230, (3), and X.7.3,
pp. 1231–1233, proposition and (5)–(7). The criterion uses the elliptic
row estimates for the adelic discrete model. The decomposition into a
sequence of compact tests and the resulting hypothesis on their masses
are part of this reduction.

Fix the adelic discrete model and counts for the quotient and all proper
induction sources. Fix the outside levels and exceptional places. Let
$v_i$ be a sequence of compact tests invariant on the left by the image
of one compact open subgroup of the finite adelic points. This subgroup
can differ from the levels used to select the Hecke characters.

Choose a slice for the height map. For each finite list $X$ of directions
at infinity, let $D_X=1-\sum_k D_{X_k}^2$ use the kernel derivatives of
`ellipticTest`. Assume that for every such list and every $m\geq 0$,

$$\sum_i \int \operatorname{frequencyMass}(D_X^m v_i)(p)\,dp < \infty.$$

Here the mass integrates the absolute partial height Fourier transform of
the normalized split test over the slice. The assumption concerns the tests
alone once the slice and normalization are fixed.

Then the integrals $\int |t_{j,i}(p)|\,dp$ are summable over pairs $(j,i)$.
Here $j$ consists of the infinitesimal and outside Hecke characters, and
$t_{j,i}$ is `AdelicDiscreteModel.value` on $v_i$, including the proper
terms with their prescribed coefficients. Applying the criterion to an
almost compact epsilon image still requires a decomposition satisfying
these finite level and mass hypotheses.
