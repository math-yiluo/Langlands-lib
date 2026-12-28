# The integral character test in a geometric chart

`Langlands.Ngo.EndoscopicKottwitzStatement` is a sufficient criterion for
character descent in the comparison of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 8.2.7, pp. 147–149. It combines the Weyl condition
following Corollary 3.9.6 with the description by central components in
Proposition 3.9.7, pp. 52–53, in a form adapted to the Kottwitz norm law.

Let $J$ be a torus over a nonarchimedean local field $F$, with maximal
unramified extension $U$ inside a separable closure $K$. Fix a based root
datum $D$, a dual torus point $\kappa$, and a linear isomorphism $C$ from
the cocharacter lattice of $D$ to that of $J_K$. Suppose a Galois-fixed dual
point $\xi$ of $J$ pulls back to $\kappa$ under $C$.

* `HasEndoscopicInertia` requires each inertia element to act in this chart
  by a Weyl element of the subsystem whose coroots are killed by $\kappa$.
  Only membership in the image is needed, so the contravariant coweight maps
  give the same condition as their inverses.
* Take integral models $M,N$ of $J$, with $M$ smooth with geometrically
  connected fibres. `HasCentralRepresentatives` asks that for each
  $b\in N(\mathcal O_U)$ there be a $c\in J(U)$ with $b/c\in M(\mathcal O_U)$
  which over $K$ has the form $c=(C y)(\zeta)$, where $\zeta\in U^\times$ has
  finite order and $\zeta^{\langle\alpha,y\rangle}=1$ for every root of $D$.

The conclusion is `IntegralKottwitzTest N hJ ξ`. Every cocharacter lifting
the geometric Kottwitz class of such a $b$ evaluates to one under $\xi$.
Indeed, centrality gives divisibility by the order of $\zeta$ in the reflection
formula. The resulting divided differences are killed by $\kappa$, which is
the subgroup condition of `TorsionKottwitzStatement`. The hypotheses leave
the geometric construction of the chart and representatives open.
