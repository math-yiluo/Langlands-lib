# A locally integrable density for regular star transfer

Let $F$ be a characteristic-zero nonarchimedean local field, $n>0$ and $G=\mathrm{GL}_r(F)$. Use the determinant twist of a central cocycle with coefficients in $\mu_n(F)$, a faithful coefficient character $\varepsilon$, and local splitting data for the projection $p$ of the twisted cover. Take Haar measures $\mu$ on $G$ and $\nu$ on the cover agreeing on local sheets, with $\mu$ also right invariant. Fix an irreducible square-integrable representation $\pi$ of $G$ on a complex vector space in `Type` and $C\in\mathbb C$.

Let $A$ be $C$ times `kpRegularStarDual` applied to the distribution character of $\pi$ for $\mu$. Theorem `kpRegularStarDensity` proves `KPRegularStarDensityStatement`. There is a locally integrable function $\theta$ for $\nu$ such that at every $g$ with $p(g)$ regular semisimple, $A$ has local value $\theta(g)$ and

$$
\lvert\theta(g)\rvert \Delta(p(g))\le B
$$

for a common nonnegative constant $B$. For every Schwartz–Bruhat test $f$ supported over this regular locus, $A(f)=\int f\theta\,d\nu$. The assertion of equality is restricted to these tests because the dual uses an algebraic extension of the ordinary character functional.

The argument uses the distribution calculation in `KPRegularLiftTrace` without requiring a lift. At a corrected star, `kpRegularStarLocalValue` evaluates the local value by the weighted character root sum times $C/(\Delta(p(g))|n|_F^r)$. Apply `kpRegularRootBound` since the finite coefficient character has modulus one. Translating by a kernel element changes the value by a scalar of modulus one, so the estimate holds on the whole fibre. At regular nonpowers the local value is zero by `kpRegularStarDual_nonpower`.

Choose these values on the regular locus. In `kpLocallyIntegrable_of_regular_bound`, local uniqueness implies local constancy there, hence almost everywhere strong measurability by conullity. On a compact open neighborhood the reciprocal Weyl factor is integrable by `kpDiscriminantTestMass_integrable` for its characteristic function. The bound thus gives local integrability across the singular set as well. Finally `HasLocalValue.integrable_mul_and_eq_integral` yields the formula on regular tests.
