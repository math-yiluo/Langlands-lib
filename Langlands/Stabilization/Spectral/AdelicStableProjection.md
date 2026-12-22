# Stable projections with varying ramification

`AdelicStableProjectionStatement` formulates the separation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.5(i), p. 1213, in the generality used for the stable discrete part in
X.5.8, pp. 1217–1218. For the inner quasi-split space with trivial character,
stability means vanishing on products with a stably null displayed factor.
Given stability at all admissible levels, the assertion for each pair
$(\nu,c^V)$ is vanishing of its trace on those products at $V$.
The converse at $V$ follows from semi-finiteness alone once all its projected
traces have this vanishing.

The hypotheses `DetectedBy` and `RowPeaks` are the local spectral detection
and multiplier inputs in `StableParts`. Here `SphericalInsertion` asks that
the outside Hecke operator on a product have a left spherical realization,
with trace vector in the span of products keeping the original displayed
factors. On each constituent with spherical label $c^V$, the integrated
operator must acquire the scalar $c^V(b)$, where $b$ is the inserted Hecke
function. This test operation is an explicit hypothesis.

The statement also gives two test facts. A decomposed test has the outside
units of `IsUnitOff`. A left spherical test, even with nonunit factors, can
have nonzero integrated operator only on representations admitting outside
fixed vectors. Thus one may project at $V$ without assuming every constituent
of the original combination has such vectors.
