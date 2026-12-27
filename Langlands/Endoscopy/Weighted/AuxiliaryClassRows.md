# Auxiliary rows supported on a lifted stable class

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.4.4, pp. 303–304, use auxiliary data to evaluate a stable distribution. The argument in II.4.8, p. 309, compares central translates near one. This module gives a sufficient criterion for the auxiliary translation step in a presentation by rational orbital integrals. The criterion is an internal construction. It requires a lift with the specified local equivariance.

## Coefficients

Let $q(j)$ be a stable class, $d$ its class lift and $p(i)$ the stable label of an auxiliary rational orbit. In `ClassSection` the regular locus is the inverse image of a set of classes. The coefficient at $(j,i)$ vanishes unless $p(i)=d(q(j))$, and on that fiber equals $\chi(c(q(j)))$, for a central coordinate $c$. The case $c=1$ gives a sum of normalized rational orbital integrals with coefficient one.

For all sufficiently small $t$, the action $\sigma_t$ sends the locus into itself, $d(\sigma_t x)=\sigma^{\rm aux}_t d(x)$ there, and the central coordinate changes by multiplication by $\nu(t)$ for a continuous homomorphism $\nu$. These conditions are uniform on that locus. `ClassSection.rows` proves `TranslatedRows` for translations having the prescribed action on labels and trivial representative factors. Invertibility of the auxiliary class action preserves and reflects equality of labels. Continuity puts $\nu(t)$ in the compact open subgroup on which the unramified character is trivial.

## Translation of rational representatives

`ClassOrbits` uses a rational orbital presentation with trivial twisting character, a stable projection and a central motion. It requires enumeration of the regular rational orbits, the compatibility of rational with geometric conjugacy, transport of stabilizer measures and scalar normalizations, and the indicated test chart. Translation of regular points in both directions gives coverage. `Rational.translation` then chooses the permutation and pullback on tests. A change of representative is a rational conjugacy, hence gives the same stable label by the closure criterion of `StableProjection`. Thus `ClassOrbits.translations` constructs `OrbitalTranslation.Motion` with the given chart, point translation and induced class action.

Every fixed central translate used in the auxiliary average acts by a left translation on this chart. Its pullback commutes with the moving pullback by centrality of the latter and injectivity of the chart. `ClassOrbits.unitMotion` combines this commutation, the row calculation and an ordinary `UnitDescent` calculation for translations on that chart. The existence of the lift, subgroup measure transport and ordinary descent remain hypotheses.
