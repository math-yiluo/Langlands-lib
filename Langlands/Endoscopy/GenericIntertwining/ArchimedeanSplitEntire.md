# Recovering the split step from entire Jacquet families

This module derives the Jacquet inputs to `SplitStep` for the principal series reduction of AGIKMS v3, §2.6, pp. 52–53. The integral convention follows §2.7, Proposition 2.7.3, pp. 58–59. The argument below allows either exponent to lie outside the translated chamber in the definition of `EntireJacquet`.

A `SplitDirection` is a strictly positive exponent $\delta$ on the parabolic whose evaluation on the Iwasawa height of the inverse split chart is $\log(1+\|x\|^2)$. For any initial exponent $\nu$, `positive_ray` puts $\nu+t\delta$ in any fixed translated chamber for all sufficiently large real $t$. Indeed there are finitely many positive roots. Each has at most one trace dual and the real slope there is strictly positive. Thus `SplitDirection.continues` supplies a continuation on $\nu+z\delta$ with a domain of integral agreement meeting the positive real axis.

For the source one also needs the ordinary integral at $\nu$.

* `EntireJacquet.measurable_integrand` transports a section to a point of convergence and back. The continuous exponential multiplier transfers almost everywhere strong measurability of the integrand. Only the open sets of the group need to be measurable for this step.
* `SplitDirection.integral` uses this measurability, the measure preserving cell chart and the unit norm of the character to transfer integrability from the unweighted scalar chart to the group cell. The restriction of the entire family is a scalar `Split.Continuation`. Its value at zero agrees with the ordinary integral by `Continuation.source`. That lemma uses `DifferenceBounds.boundary` with second function zero, so ordinary integrability suffices.

`SplitStep.of_entire` takes two such directions, the two entire families, the root and cell charts, an upper triangular weight and a scalar `SplitFormula`. The latter supplies source chart integrability for every section. The theorem constructs a split step with the specified scalar coordinate. In particular, if the Weyl operator $J$ realizes the root integral, `SplitRoot.coefficient` gives
$$
\gamma\,\Omega'_{w\nu}(J f)=\Omega_\nu(f).
$$
The real and complex formulas are available on the respective strips of `SplitFormula.real` and `SplitFormula.complex`. This derivation assumes existence of the entire families, compatibility of the geometry and measures, and uses the same character and additive measure on both charts.
