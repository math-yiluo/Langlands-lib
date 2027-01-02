# Multipliers of germs of eigendistributions

This module develops a local argument for `LinearFieldDistributionVanishing`. A germ at $x$ is used through equations for tests supported in sufficiently small neighborhoods. `Kills` and `Annihilates` express annihilation of the germ by a complex or real multiplier. For a nonzero germ an annihilating multiplier must vanish at $x$. Indeed, one can localize with a bump equal to one near $x$ and apply `distributionSymbolSupport`.

Write $D_i$ for differentiation along a linear field. The equation $T(D_i a)=z_iT(a)$ applied to $pa$ has two consequences. If $p$ annihilates the germ, so does $D_i p$. If all $D_i p$ annihilate it, $pT$ satisfies the same eigen-equations.

Suppose $p$ vanishes on the support in the domain. At each point of that support `distributionSupportPower` gives a positive power annihilating the germ. Let $p^nT$ be the last nonzero germ before the first vanishing power. Differentiating $p^{n+1}$ shows that $D_i p$ annihilates $p^n T$. Thus $D_i p$ vanishes at the point. This proves `tangent`.

For finitely many fields, `Bounded` expresses that all sufficiently long iterated field derivatives are zero. Given such an equation $p$ of the support and a nonzero eigengerm, `clear` produces a nonzero eigengerm annihilated by $p$, retaining all previous real smooth annihilators. The induction first imposes annihilation by each $D_i p$ in turn, using tangency. Then it multiplies the resulting germ by the last surviving power of $p$. The product rule now guarantees that the eigen-equations persist. `Refines` keeps track of these properties so the procedure can be repeated for finitely many equations.
