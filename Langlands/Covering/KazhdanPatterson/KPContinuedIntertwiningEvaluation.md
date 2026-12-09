# Continuous linear evaluation of continued intertwining operators

Let a sequential barrelled Baire space over \(\mathbb C\) map linearly to cover
functions, with image in the Kazhdan–Patterson section space of one inducing
character. Assume that evaluation at every cover point is continuous on the
source space.

`exists_linearEvaluation_kpNormalizedIntertwining` treats the common domain of
absolute convergence. Each integrand, as a function of the input vector, is the
evaluation at the Weyl-translated integration point times a scalar height.
`kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily` gives integrability for
each vector. `integrableLinearKernelContinuity` makes the coordinate integral
a continuous linear form, which is then multiplied by the output height factor.

`kpContinuedIntertwiningEvaluation` takes continuations for those
vectors with a common holomorphy domain \(U\).
`isMeromorphicOn_kpChamberGlue_kpNormalizedIntertwining` glues each continued
family to the normalized integrals on the chamber. The chamber supplies the
open patch of continuous linear evaluations for `meromorphicLinearEvaluation`.
The result bundles the forms with their agreement with the given continuation
at all parameters in \(U\).

The integral and its height normalization are the adelic Borel intertwining
construction of Kazhdan–Patterson, *Metaplectic forms*, §II.1. The continuity
argument here is derived from the chamber agreement and the two scalar
continuity results named above.
