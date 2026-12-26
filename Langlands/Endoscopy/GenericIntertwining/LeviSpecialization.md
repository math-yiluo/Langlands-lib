# Whittaker comparison at a normalized same-Levi value

The normalized value in `SameLeviContinuation` is specified by a holomorphic family agreeing with the rescaled unnormalized family on an open set dense in a neighborhood of the parameter. This module uses that precise hypothesis in the nonarchimedean reduction for AGIKMS v3, §1.8 and §§2.1–2.3.

`Lift.LineEvaluations.whittaker_of_frequent_scaling` allows two different accumulation arguments. At the starting parameter the coefficient equation on a set of accumulating points gives equality of meromorphic germs on each flat section. Continuation gives the germ at zero. There the unnormalized functional evaluation needs to agree with the rescaled normalized evaluation only at points accumulating at zero. The product of the coefficient and the rescaling factor tends to one. Uniqueness of the limits of the two evaluations along the common points gives the Whittaker equation. `RegularValues.whittaker_frequent` supplies this limit using the classical factor comparison, with the Arthur scalar nonzero on a punctured neighborhood.

`Lift.JacquetLine` records the two Jacquet continuations. To test a holomorphic same-Levi family on the target functional, `JacquetLine.analytic` expands its output as a finite sum of flat sections with analytic coefficients. Translation preserves flatness because the Weyl representative belongs to the compact subgroup. Each translated section therefore has analytic Jacquet evaluation. The finite sum and analytic correction give the required continuity at zero.

For `IntegralFamily.LeviPresentation.whittaker`, let \(R_0\) satisfy `SameLeviFamily.IsNormalizedValue` for the unnormalized family \(L\) and scalar entries \(r\). On the open set in this definition the holomorphic witness has the relevant entry \(r_z^{-1} L_z\). This set accumulates at zero even if it omits zero. On common regular parameters, `LeviPresentation.decomposition` and the assumed scalar equality \(\kappa_z r_z^{-1}=A_z^{-1}\) with the inverse Arthur scalar yield the rescaling on Weyl operators. The preceding argument gives the equation at zero. Agreement of the witness with \(R_0\) on the specified pair gives precisely

\[
 \Omega_{w,0}\bigl(w.\mathrm{normalizedOperator}(\pi_0,R_0,\kappa_0)f\bigr)=\Omega_0(f).
\]

The theorem assumes the same-Levi presentation and normalized value, a maximal chain, the two Jacquet continuations, meromorphic unnormalized evaluations and a punctured regular locus, together with the analytic correction and the stated scalar and factor comparisons. It requires no value of the unnormalized integral at zero for the comparison.
