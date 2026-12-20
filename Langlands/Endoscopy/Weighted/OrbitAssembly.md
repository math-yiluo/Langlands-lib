# Finite sums of modified orbital integrals

The deformation in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–196, combines intermediate Levi
integrals with coefficients from root factors. Arthur, *The local behaviour
of weighted orbital integrals*, §5, Lemmas 5.3–5.4, pp. 248–249, and §6,
(6.4)–(6.5), pp. 252–254, relates the modified weights to the limit
computation. `OrbitAssemblyStatement` states two deductions in the chart
setting of `OrbitDeformation` and `ExtremalHeights` without proof.

For `OrbitChart.LeviData.Corrects`, let $v$ be the weight in the iterated
orbital integral with the discriminant factor, test and measures of $C$.
At all sufficiently close parameters in general position, almost everywhere
in the order of integration from the outside in, impose the following on
the nonzero set of the pulled back test. There are heights $H$ with
positive orthogonal negatives, projecting to the given intermediate heights
whose negatives are also positive orthogonal. The value of $v$ is the
spectral weight of $H$ modified by the specified root list and symmetric
logarithms. The witness $H$ may depend on the point.

`CorrectedComparisonStatement` assumes eventual iterated integrability
of each intermediate weight against the test. It asserts the same for $v$
and generic equality of `C.orbital v` with `A.deformation`. Indeed,
`SignedLeviStatement` gives the pointwise finite sum after multiplication
by the test, including where the test vanishes. The coefficients depend
only on the parameter. Successive uses of linearity in the radical, orbit
and outer integrals preserve the coefficients and the common discriminant
factor.

The set `correctedTerms` consists of these `C.orbital v` with nonempty
compact region, compatible root and Levi data, and extremal vectors with
`Realizes`, `Denominators` and `Bounds` as in `ExtremalHeights`. Under
`SeparatesConstants`, `AssemblyLimitStatement` concerns any function $f$
generically equal to a finite complex linear combination of such terms.
It asserts convergence in general position to the actual `limUnder` and
`CompactValue` at this limit. When the identity is excluded from general
position the value of $f$ there is arbitrary.

For each summand `ExtremalLimitStatement` gives the needed intermediate
integrability and the compact expression for the deformation. The first
comparison transfers this expression to the summand. The polynomial degree
bound need not be uniform in the set of generators. For a sum, raise both
bounds to their maximum by retaining the same polynomials and weakening
only `LogChart.degree`. This preserves all the integrals in `compactTerms`.
Induction on the span then gives a compact expression for the combination.
The limit is unique since general position is dense under separation.
The statement requires a generic presentation by these terms and does
not construct an orbital chart for an arbitrary distribution.
