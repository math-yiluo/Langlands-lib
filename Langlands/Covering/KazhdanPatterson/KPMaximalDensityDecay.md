# Pointwise estimates for the trace density along a maximal ray

Work over a characteristic-zero nonarchimedean local field with a degree $n>0$ cocycle cover of $\mathrm{GL}_r$, $r>0$, and local splitting data. Write $p$ for projection and $\Delta$ for `kpWeylDiscriminantFactor`. Fix a two-block Levi and put $t=$ `kpLeviPrefixUniformizerPower` for the first block and $q=$ `kpBlockJacquetCharacter` evaluated at $t$. Let $b$ give the regular character values of a smooth irreducible square-integrable linear representation. Suppose $\theta$ vanishes over singular elements and on regular projections satisfies $|\theta(g)|\Delta(p(g))\le A$ for $A\ge0$ and

$$
\Delta(p(g))\theta(g)=\sum_{u^n=p(g)}\Delta(u)b(u)w_g(u),\qquad |w_g(u)|=1.
$$

For a covered Levi element $m$ with projection in `compactSlopeSet r 1 1`, `kpMaximalDensityDecay` proves `KPMaximalDensityDecayStatement`. The sequence $q^k\theta(mt^k)$ tends to zero. For every $k>0$ its norm is at most $|q| A |\Delta(p(mt))^{-1}|$, using Lean's convention for inversion at zero.

This internal deduction combines `kpUnitBlockGeometry`, `kpParabolicTriple_modulus` and `kpRootTraceDecay`. The positive powers of the translating scalar have strictly increasing valuations across the two blocks. Hence regularity at every positive level is equivalent to regularity in each block of $m$. When this fails the sequence vanishes from level one on. Otherwise $\Delta_k=\Delta(p(mt^k))$ is the product of the block discriminant factors of $m$ times the covered inverse half-modulus at $m$ times $q^k$. In particular $\Delta_1$ is positive. The normalized sequence equals $q\Delta_1^{-1}$ times $\Delta_k\theta(mt^k)$ for $k>0$. This last sequence has the required decay by the weighted root formula and is bounded in norm by $A$ at every positive level.
