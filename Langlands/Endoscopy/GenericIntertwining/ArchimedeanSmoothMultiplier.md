# Entire multipliers of smooth integral families

`MeromorphicFamily.multiply` multiplies the operators by a scalar \(k\)
whose meromorphic presentation has the whole parameter space as its
holomorphy domain. It keeps the original operator domain, even when \(k\)
vanishes. The construction comes from the separate scalar factors in the
chosen-representative product law in `ArchimedeanChosenProduct`.

Smooth picture coefficients acquire exactly the factor \(k\), so the
product rule proves `SmoothHolomorphic.multiply`. Scalar multiplication
preserves continuity of the operators. On the common regular set, one
can multiply the comparison with \(cJ\) on each finite vector by \(k\).
Thus `NormalizedBy.multiply` and `SmoothIntegral.multiply` retain the
same integral continuation \(J\), with the scalar \(kc\). In particular
no nonvanishing condition on \(k\) is used to specialize the product.

For compact labels \(i,j\), write \(p_i\) for the linear isomorphism
transporting parameters to the source of the ratio lift. A system factor
\(k_{ij}\) uses the common parameter. `Normalization.multipliedLift`
therefore uses \(k_{ij}\circ p_i^{-1}\) on the individual integral.
Pulling its domain and values back by \(p_i\) recovers the domain and
output functions of `withMultiplier`. `Smooth.multipliedLift` proves the
integral comparison with the original root volume for every lift equal
to the ratio.
