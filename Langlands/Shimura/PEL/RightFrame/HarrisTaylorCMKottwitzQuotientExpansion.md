# The finite geometric expansion on the Harris quotient

Let \(H=G_1\times G(\mathbb A_f)\) and let \(\Lambda\) be the image
of \(G(\mathbb Q)\) in \(H\).
`KottwitzGlobal.quotientIntegratedAction` integrates the right regular
action on \(L^2(\Lambda\backslash H,\nu)\) against a continuous
compactly supported test and Haar measure on \(H\). The quotient
measure \(\nu\) is compatible with counting measure on \(\Lambda\).

`rationalPoint_injective` in `HarrisKottwitzQuotient` uses evaluation at a finite place and injectivity
of scalar extension to identify the rational points with their image.
`isTwistedConjugate_rationalPoint_iff` uses this injection to identify
ordinary rational conjugacy with conjugacy by \(\Lambda\) in \(H\).

Assume \(\Lambda\) is discrete, \(\Lambda\backslash H\) is compact and
the test has a trace-class action. Suppose that on each rational conjugacy
orbit the test agrees with the corresponding function `orbitTest`.
`GeometricSide.value_eq_quotientTrace` then identifies the trace with the
finite sum of `GeometricSide.value` using its supplied representatives
and compatible measures. The proof takes the identity twist in
`integrable_twistedKernelDiagonal_and_operatorTrace_eq` and unfolds the
diagonal integral with `hasSum_twistedOrbitalIntegral_of_isCompatible`.
Compactness of each rational centralizer quotient gives finite volume.
The orbitwise equality identifies the descended integrands on every
centralizer quotient.

This is the specialization of the compact kernel expansion to the
quotient and orbit tests of Kottwitz (1992), §4, equation (4.1), printed
p. 660. The quotient and the geometric sum are defined in
[HarrisKottwitzGeometricSide](../HarrisKottwitzGeometricSide.md).
