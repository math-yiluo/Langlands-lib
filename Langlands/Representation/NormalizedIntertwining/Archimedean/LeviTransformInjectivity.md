# Injectivity of a Levi distribution map

`HasInjectiveLeviDistributions` says that the block distributions have trivial kernels on the compact-finite parts of their principal series. `IsLeviQuotient.toLinearMap_injective_of_distributions` lifts this property to the induced Levi distribution map for every coarse parameter and its singleton refinement.

Restrict each distribution to the compact-finite principal series. Smoothness and finiteness of the measures give linearity there. A trivial kernel gives an algebraic left inverse from the full space of block functions back to the compact-finite principal series. The product of these left inverses recovers each compact slice, since `LeviTransformInduced` expresses the slice of the transformed function by applying the individual distributions to the factors in a finite sum of products. Iwasawa decomposition, unipotent invariance, and the nonvanishing of the inducing character recover the input function from its compact slices.
