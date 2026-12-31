# Class distributions and spectral traces on one matching family

`MWRecovery.matching` combines the [geometric transfer evaluation](MWTransfer.md)
and [simultaneous coefficient recovery](MWCoefficients.md) with the spectral
trace comparison of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. II, VI.5.4 (pp. 696–697), X.5.9 (p. 1218),
X.8.1 (p. 1241) and X.8.5 (p. 1247).

Fix a Hecke comparison, a level containing the ramified places and an
`MWTransfer` on the geometric side of that very level. Assume stability
of the lower coefficients. For each test with the outside units,
`MWMatching` gives existence of a family of tests matching it on the
active data. Every such choice gives the pair trace at height zero,
the spectral trace at each radius, the total discrete trace and each
invariant class distribution. The last three formulas use the same
active set and Hecke weights. The geometric formula includes the
exceptional classes and uses the host stable value at the maximal
datum in the quasi-split inner case.

To construct a family, take the matches given by discrete decomposition
on active indices. On inactive indices any test obtained by eventual
transfer suffices. For an arbitrary matching family, restrict to the
active indices and apply the comparison's evaluation at a pair. The
size comparison uses the pair identity and preservation of the norms
to compute each radius. At the level of the total trace use the finite
sum from discrete decomposition and evaluate each transferred stable
trace on its matching test. `ComparisonData.of_pairs` identifies the
Hecke weights with the MW coefficients. Finally the class identity from
`MWRecovery.atLevel` permits `MWTransfer.endoscopic` to evaluate the
invariant distribution using that same family.
