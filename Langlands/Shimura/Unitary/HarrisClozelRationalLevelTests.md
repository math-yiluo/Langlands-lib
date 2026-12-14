# Rational tests at a level

`IsRationalLevelTest J f` expresses the elementary function conditions needed to form a rational Hecke element. The complex function has compact support, has rational values and is invariant under left and right multiplication by the subgroup `J`. The conditions are preserved by pullback through a continuous group isomorphism carrying the source level into the target level, and by products in separate variables if the projections of the product level lie in the individual levels. For compact support the product is supported in the product of the closed supports.

For an open level, `exists_hecke` takes the rational values at representatives of the cosets modulo `J`. Right invariance makes these independent of the representatives. The image of the compact support in the discrete quotient is finite, and left invariance gives a fixed vector for the permutation action. This constructs the required element of `LevelHeckeAlgebra` and proves local constancy of the function.

Conversely `isRationalLevelTest_hecke` applies at compact level. As in `KottwitzSplitChartSemisimpleIntegrability`, the support is covered by the finitely many level cosets coming from the support of the fixed vector. Invariance uses the two multiplication identities of `KottwitzSplitChartHeckeIdentification`. These are derived tools for grouping local tests over a rational prime.
