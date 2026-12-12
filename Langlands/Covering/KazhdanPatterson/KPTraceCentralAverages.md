# Local traces and central averaging

The function `centralCharacterCoefficient` pairs a test function transforming by the inverse of the central character with an algebraic matrix coefficient on the central quotient.

## Origin and scope

The matching condition `AreKPCentralAverageMatching` in `KPTraceComparisonStatement` uses central averages, while its local traces use the original Schwartz–Bruhat functions. The quotient function here comes from applying the Weil integral formula to `Hecke.integratedAction_dual`. It explains how the fixed central character in the comparison enters a local trace. The motivation is Flicker and Kazhdan, *Metaplectic correspondence*, §§6, 8, 18 and 20, especially the matching identity on p. 63 and (20.1) on p. 85. The construction uses the Library definitions `centerAverage` and `glCentralAverage` and does not require the global spectral identity.

## The quotient function

Let $Z$ be the center of $G$. Suppose $\rho(z)v=\omega(z)v$ for $z\in Z$ and all $v$, and $\varphi(zg)=\omega(z)^{-1}\varphi(g)$. For an algebraic complex linear functional $L$, the function is
\[
  Zg\longmapsto \varphi(g)L(\rho(g)v).
\]
The two transformation laws cancel, so `QuotientIntegration.descend` gives a well-defined function. No topology on the representation space is needed.

For right-invariant $dz$ on $Z$, `centerAverage_mul` gives the required transformation law for $\varphi(g)=\int_Z f(zg)\omega(z)\,dz$. The change of variable is right multiplication by a fixed element of $Z$. The same calculation with the scalar homomorphism gives `glCentralAverage_mul`. Both hold for the total Bochner integral. By moving $L(\rho(g)v)$ inside the integral and using scalar action, `centralCharacterCoefficient_centerAverage` identifies the quotient function with the subgroup average of $g\mapsto f(g)L(\rho(g)v)$.

## Traces

For a smooth representation and Schwartz–Bruhat $f$, the last function is locally constant by `Hecke.orbitMap_locallyConstant`, and its support lies in the compact support of $f$. Given a compatible quotient measure, `integratedAction_dual_centerAverage` therefore calculates $L(\rho(f)v)$ by integrating the quotient function. Algebraic linear functionals separate vectors. Thus equal central averages give equal integrated actions, and for admissible representations equal finite-rank traces (`distribution_eq_of_centerAverage_eq`).

`distribution_eq_of_centerAverage_eq_haar` obtains the quotient measure from `QuotientIntegration.compatibleMeasureExists` for a second countable, locally compact, totally disconnected Hausdorff group with two-sided Haar measure and Haar measure on its center. The center is closed, and commutativity makes its measure right invariant.

In positive rank, `centerAverage_scalar` transports both the measure and the character along `GeneralLinear.scalarCenterContinuousEquiv`. The integral change of variables gives exactly `glCentralAverage`, with no additional constant. Over a nonarchimedean local field, `distribution_eq_of_glCentralAverage_eq` uses `BaseChange.generalLinear_haar_rightInvariant` to apply the preceding trace result with arbitrary Haar measures on the group and on the scalars.
