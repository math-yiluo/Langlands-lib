# From common regular values to a real equisingular Levi class

`KOrbitalLeviPassageStatement` concerns a real induced Levi space \(R\)
of a \(K\)-space and orbital data \(C\) for \(R\). Assume finite geometric
outer order on the ambient components in the support of the Levi. A common
regular index is strongly regular both in the Levi and in the ambient space.

Each such index \(p\) has a unique evaluation distribution \(\delta_p\)
in the sum `kEquiGeom R C` over the rational equisingular classes. For
every linear functional \(F\) on this sum tensored with the dual measure
line, there are data \(v\) on the regular Levi indices satisfying
\[
  v(p)=F(\delta_p\otimes\mathrm{coord}(C))
\]
at every common regular index. `kCommonData` leaves all other values free.

Fix a rational equisingular class \(s\). For each \(a\) let \(W_a(t)\)
be finitely supported complex weights on regular Levi indices. Write
\(S_a(v)(t)=\sum_p W_a(t)(p)v(p)\). Assume the following two conditions.

* `kLeviApproach` requires the support to be common regular for all
  sufficiently small positive \(t\), for each \(a\). In each component
  the active points must eventually lie in every neighborhood of the
  full fibre over the orbit of \(s\) in that component.
* `kTaylorDetection` requires that if all sums on the regular evaluations
  of an orbital quotient test are \(o(t^n)\) for every \(n\) at \(0^+\),
  the test has zero germ over this fibre.

Suppose \(F,G\) satisfy `kEquiLocal` and have common regular data \(v,u\).
Local representability means that at each equisingular class a single
measured test gives both the pairing on the class and the nearby common
regular values up to a `kRegularNull` error. If each \(S_a(v)-S_a(u)\)
is \(o(t^n)\) for every \(n\), then \(F,G\) agree after inclusion of the
entire measured summand at \(s\). This comparison requires no smooth
extensions of the sums.

For the finite formula assume also finite-dimensional chart models,
orbit representatives in each component, a closed coefficient model
for the local quotient, and `kTaylorSampling` (compact approach with
control of orbit limits and extensions for all quotient tests).
In `kTaylorSampling` and in the conclusion, an extension \(g\) agrees
with the sum for all sufficiently small \(t>0\) and satisfies
`ContDiffAt ℝ ∞ g 0`. For each finite \(n\) there is a neighborhood of
zero on which \(g\) is \(C^n\). This neighborhood may depend on \(n\).
Each \(d\) in `geomOver C (kEquiOrbit R s)` then has finitely supported
coefficients \(c_{a,n}\) independent of \(F,v\). For every such locally
represented \(F\) with data \(v\), the sums \(S_a(v)\) admit such
extensions \(g_a\). For every choice of these extensions and every
dual measure \(m\),
\[
  F(\iota_s(d\otimes m))
   =m(\mathrm{vector}(C))\sum_{a,n} c_{a,n}\, g_a^{(n)}(0)/n!.
\]

This criterion applies the local representation equations of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.11, pp. 489–490, (1)–(4), to `KOrbitalTaylorDetection`
with values specified only on common regular indices. It assumes local
representability and detection. It does not construct the weighted orbital
integrals or establish their regular comparison.
