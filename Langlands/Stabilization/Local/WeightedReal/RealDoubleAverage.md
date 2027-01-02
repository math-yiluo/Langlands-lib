# Two central averages of a geometric distribution

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, V.2.1, printed p. 496, the argument for (1) on p. 492 changes
the order of the integrations against \(\lambda_1\) and
\(\lambda_\natural\) on the common auxiliary group. `RealDoubleAverageStatement`
gives the analytic interchange for the two projections upstairs.
Compatibility of the transfer factors with the projections is a separate
question.

Use two auxiliary presentations on the same smooth real chart \(J\).
Write \(i:C\to J\) for the central inclusion in \(Y\), \(j:D\to J\)
for the inclusion in the other system \(Z\), and \(\pi:J\to J/C\) for
the first projection. Assume \(\pi j\) is a closed subgroup embedding.
This expresses the position of the second kernel in the fibre product
used on pp. 494–495. Write \(\chi,\psi\) for the two characters, and
use arbitrary Haar measures \(dc,dd\) throughout. The compact invariant
quotients use the respective upstairs measures with trivial orbital
character. `Transfer.Archimedean.OrbitalStatement` and
`Transfer.Archimedean.CentralAverageStatement` are the explicit
Endoscopy premises.

For a compact smooth test \(f\), write \(L_z f(y)=f(zy)\). The first
forward average `IsRealCentralAverage` is the relation
\[
  g(y)=\int_C\chi(c)f(i(c)y)\,dc.
\]
The test \(g\) transforms by \(\chi^{-1}\) and has compact projected
support, as in II.1.10 (4), p. 214. Write \(k\) for the analogous
average over \(D\). In evaluations below each test is projected to its
corresponding quotient.

For any geometric form \(\delta\) in the first compact invariant dual,
the function
\[
  F(c,d)=\chi(c)\psi(d)\,\delta(L_{i(c)j(d)}f)
\]
is integrable for \(dc\times dd\). In particular this concerns forms
supported on finitely many orbits, with no restriction to orbital
measures. Suppose \(\epsilon\) in the second compact invariant dual
has the same values on every compact test. Let \(\rho,\sigma\) be the
germ projections `RealAuxiliaryProjects` of \(\delta,\epsilon\) in
their respective systems. Then the following outer integrands are
integrable and
\[
 \int_D \psi(d)\rho(L_{j(d)}g)\,dd
 =\int_{C\times D}F\,d(dc\times dd)
 =\int_C \chi(c)\sigma(L_{i(c)}k)\,dc .
\]

The closed embedding bounds the second variable on the inverse image
of a compact set under the product of the two inclusions, and then
closedness of the first inclusion bounds the first variable. Compact
central transport modulo the derived subgroup turns this into a bound
for the joint coefficient near the supporting orbits. The weak integral
formula for a geometric projection evaluates the inner integral of
each order on the translated average. Fubini's theorem gives the two
equalities.
