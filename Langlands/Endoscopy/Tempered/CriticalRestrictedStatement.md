# The restricted comparison before tempered scalar removal

`CriticalRestrictedStatement` specializes the early comparison to the local system of `CriticalDomain.comparisons`. It gives both the restricted field and its finite-place application for every index of the fixed standard degree. The domain is a parameter. To use this statement at a site and row one must prove membership in that domain.

## Inputs and degree

Fix finite-place products, the adjoint sign result and the sigma result. Assume the family Hecke and cofinality implications and their indicated lemmas. `CriticalDomain.Supplied` requires the data of `CriticalRow.Supply` on each matched assembled row with its finite-place and spectral tests. These include a realization of the global parameter and the individual comparisons, predictions away from the selected data, local forms, packet data and spectral hypotheses for the applicable case. In particular, the implication does not construct a globalization or prove those individual comparisons from smaller degrees alone.

Let $C$ be the comparison system with independent later and spectral predicates. At $H$ of the chosen degree assume `(A.componentClaims C).Below H`. The supply has access to `CriticalSite.Lower`, which gives the proper residual Levi and strictly smaller groups, including the ordered factors subject to the tests in that definition. There is no input of the final spectral conclusion at $H$, the later comparison at $H$, the local intertwining identity sought at $H$ or a scalar-one result.

## Conclusions

* `C.restricted H` gives the critical degree bounds and both component readings on assembled rows with the required tests. It gives the principal case outside the singleton symplectic double, the companion case on that singleton, and the enlarged alternative throughout. The regular singleton uses the other projection of the same doubled construction.
* For a matched row with the local compactness, Haar, nonarchimedean and table presentation hypotheses, the conclusion also gives the degree bounds and a summation index $y$ satisfying `Selects` and `FiniteAt`. The two packet tests select the same unique marked index. `CriticalRow.connected` requires the representative of the word to belong to the identity subgroup.
* `FiniteAt` is conditional on the indicated real and auxiliary realizations, finite induction and packet data and projected tests. It uses the Haar measure of the place, the outer average on the operator side and the product of the two packet measures on the stable side. It gives nonvanishing of the averaged operator and a nonzero scalar $e$ with the stable value equal to $e$ times the operator value on the specified matching tests. Uniqueness among proportionality scalars requires matching for every source test. The statement leaves the value of $e$ open.

## Sources

The case division and the comparison before removal of the scalar are from Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–332, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §7.4, pp. 201–204. The connected qualification and the distinction between proportionality and its later normalization follow Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, Appendix D, pp. 180–182, especially D.2.2. The calculation in §D.4, pp. 188–189, starts from proportionality and is outside this implication. The formulation with a domain, a supplied family and selected projected tests combines these requirements with `CriticalProductionStatement` and `CriticalFiniteStatement`.
