# Joint approximation on archimedean correlations

`KPNormalizedArchTrace` describes a finite linear combination of `KPRealizedArchTrace` functions whose complex coefficients sum to one. Each constituent is the trace of a smooth integrated operator for an irreducible unitary representation of the infinite adelic general linear group, with `leftHaarMeasure`. A single realized trace satisfies this condition by `KPRealizedArchTrace.normalized`.

For any family $\chi_i$ of such individual traces and any normalized combination $\varphi$, `KPNormalizedArchTrace.approximate` proves that the pair consisting of the constant function one and the scalar one is in the pointwise closure of

$$
\left( (\chi_i(g^{*} \ast g))_i,\ \varphi(g^{*} \ast g)\right),
$$

where $g$ ranges over smooth compact kernels and $g^{*} \ast g$ denotes `ArchimedeanUnitary.correlation`. The first coordinates have nonnegative real parts. The second is allowed to be complex.

This is an application of `IsKPSquareSystem.one_mem_closure` to the infinite trace multipliers used in `KPApproximateTransferredComparisonStatement`. To justify the square system, `integrated_correlation` expresses the integrated test as the adjoint product. The archimedean trace class theorem applies to this correlation. Nonzero integrated images, left translation of tests and transport of integrated operators by bounded intertwiners supply the other conditions of `IsKPSquareOperatorFamily`. Thus `KPRealizedArchTrace.squareSystem` applies to the disjoint union of the given family and the constituents of $\varphi$. Evaluating the finite weighted sum in the extra coordinates is continuous and sends their unit vector to one. This gives the joint approximation without a finiteness assumption on the original family.
