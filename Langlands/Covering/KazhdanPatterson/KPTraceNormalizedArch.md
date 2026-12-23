# Prescribed central measures and test multipliers at complex places

Let $v$ be an infinite place of a totally complex number field with the trace cover data `C` in rank $r+1$. Write $d$ for `kpCenterDegree` and $q=n/d$. `NormalizedArchStatement` asserts that for any Borel Haar measure $m$ on the linear centre there is a Borel Haar measure $p$ on the covering centre satisfying `ArchMeasures`.

* Projection pushes $p$ to the image of $m$ by $q$-th powers.
* Suppose the continuous central characters $\xi,\eta$ have the specified coefficient character on the covering side and satisfy $\eta(\mathrm{archCentrePower}(a))=\xi(\mathrm{scalar}(a))$. The central averages of `linearPower` and $d^{-1}$ times `coverPower` satisfy `kpTracePlaceMatch` at the indicated star coordinate for every rational element with regular semisimple $n$-th power. This holds for every complex group Haar measure, radius and convolution index in the statement.

## Proof

`normalizedArch` transports $m$ to a measure on the multiplicative group of the completion using the inverse scalar isomorphism. `archCentre_normalized` takes the product of Haar probability on the coefficients with this measure, pushes it through `archCentreMap`, and multiplies by $d$. The map is a proper continuous surjective homomorphism, so this gives a Haar measure.

Under projection the coefficient disappears, leaving the scalar of the $n$-th power. `project_archCentreMap` factors the power into $d$-th and $q$-th powers and uses `completion_map_pow` to cancel the factor $d$. In the central average, the multiplier $1/d$ on the test cancels $d$ on the measure. Genuineness of $\eta$ cancels the inverse coefficient character of the test, leaving an integral over field units. The scalar average formula and `powers_average` now give matching, since scalars commute with every matrix and the characters agree under `archCentrePower`.
