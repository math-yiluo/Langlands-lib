# Holomorphic families of sections for SL₂

The continuation in AGIKMS v3, §1.8.1, p. 27 and §2.7, pp. 58–59, involves
spaces of functions whose covariance depends on the parameter. `IsFamily`
uses a single ambient function space on SL₂. It requires a section at each
parameter, entire evaluation at each group element and a common open right
stabilizer. In particular it does not assume analyticity of any integrals.

`FamilyStatement` states elementary properties used to reduce continuation to
compactly supported integrals. It applies over any nonarchimedean local field.
A section vanishing at the identity is a chart test, all chart tests vary
holomorphically in the indicated sense, and fixed right translation preserves
families. Every individual section extends to such a family. Finally, for a
family vanishing at the identity at every parameter, the chart restrictions
are finite sums of fixed Schwartz–Bruhat functions with entire coefficients.

The geometric reason for the last assertion is that a common stabilizer
gives a uniform neighbourhood of the closed cell where the family vanishes.
On the remaining compact set, right translations by small upper unipotents
identify chart values uniformly in the parameter. These reductions are an
internal formulation for the rank-one calculation. This module states them
without proof.
