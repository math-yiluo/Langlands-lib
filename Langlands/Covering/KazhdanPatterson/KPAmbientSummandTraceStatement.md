# Ambient tests on a discrete summand

`KPAmbientSummandTraceStatement` concerns an irreducible summand $X$ of the right action on a finite-measure adelic quotient for a positive-rank cover. The roots in the kernel have exponent dividing $n$, the local projections are local homeomorphisms and the lifted levels are open almost everywhere. An irreducible occurrence $W$ for the pure archimedean subgroup is fixed by the level families away from some finite set.

Select distinct finite places indexed by a finite type. At each selected place specify a continuous group isomorphism to its local cover, a Haar measure and an irreducible admissible isotypic model $\rho_p$ for $X$. At each remaining finite place assume an irreducible admissible isotypic model with a line fixed by the compact open lifted level. The action $\tau$ on $W$ is unitary and topologically irreducible. Both pure archimedean actions on $X$ and $W$ are continuous.

Let $j:X\to F$ be an isometric intertwiner for the restricted product acting through its finite coordinates on $X$ and unitarily on $F$, with continuous selected local orbits. Take any manifold test on the pure archimedean group with a Borel measure finite on compact sets and write $L,Y$ for its integrated actions on $X,W$. Suppose a bounded operator $L'$ on $F$ satisfies $L'j=jL^*L$. On $F$ apply the outside level projection, then $L'$, then the product of the selected local integral operators for Schwartz–Bruhat tests $f_p$ in `Finset.univ.toList` order. The outside level consists of families lying in the lifted levels and equal to the identity at the selected places.

If all these products $T(f)$ are trace class, then $Y^*Y$ is trace class and

$$
\operatorname{tr}(j^*T(f)j) = \left(\prod_p \Theta_{\rho_p}(f_p)\right) \operatorname{tr}(Y^*Y).
$$

The formula combines the restriction of finite tests, the trace-class criterion for positive archimedean tests and the local character formula on a spherical summand. Allowing an arbitrary ambient representation accommodates closed sums of summands selected by a common spectral label.
