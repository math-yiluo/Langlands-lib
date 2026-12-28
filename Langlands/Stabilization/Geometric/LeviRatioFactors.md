# Measure and central character factors of the stable rows

The global stable products in Arthur, *A stable trace formula III*,
§3, pp. 39–41, use a compatible normalization of the orbits in a
stable class. This module gives a sufficient criterion for the
factorization of the ratios in `LeviRecombinedRows`. Its hypotheses
compare lifts and volumes on centralizer quotients.

`MovedBy` expresses the change from one ordinary lift to another
by conjugation and central translation by \(z\). The transported
measure is the conjugated measure under the identification of
centralizers for the translation. Such transport exists between
points of the same orbit. The proof first moves the measure by
the inverse conjugator, as required by the convention for twisted
conjugation. It then applies central translation. The normalization
of the orbital integral acquires the factor \(\zeta_V(z)^{-1}\).

`LocalNormalization` specifies a reference quotient measure and
a central shift at each measured local index. Its `weight` is the
positive scale of the measured quotient relative to that reference,
multiplied by the inverse local character of the shift.

Fix a regular stable class \(\delta\) and a choice of local measured
representatives. `Matches` requires a common \(z\) and positive
\(b\) for this class. For each admissible tuple \(p\), require
transport from the corresponding lift supplied by the regular
normalization to the measured tuple using \(z\) times the tuple of
local shifts. Require also that on one set of finite positive
transported mass, the product of the local reference measures has
mass \(b\) times that transported mass. The conjugator and the set
may depend on \(p\).

If the common orbital ratio of the original lifts is \(a\), then
`ratio_factors` computes the product ratio at \(p\) as
\[
 b\,\zeta_V(z)^{-1}a
 \prod_i \operatorname{weight}_i(q_i(p)).
\]
Indeed, apply the transport rule, then the product measure scaling
theorem. Uniqueness of the orbital ratio identifies this scalar
with the one used in the stable sum. Multiplicativity of the central
character separates the local shifts. Under regular coverage and
`Matches` for each class, `uniform_factors` gives the factorization
for the consistent local choices simultaneously. Existence of
reference measures and shifts satisfying these classwise comparisons
is a separate normalization question.
