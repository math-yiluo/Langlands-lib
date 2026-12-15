# Computing the volume of the compact open tail

`similitudeSplitOrbitalProduct` enumerates the retained factors using `Fintype.equivFin` and transports the splitting along `piCongrLeftContinuousMulEquiv`. The inverse splitting now evaluates each local coordinate at the corresponding index in the enumeration.

`productHaarNormalization` chooses a two-sided Haar measure on the complementary group so that the ambient measure is exactly the pushforward of the product. For each retained factor take a compact neighborhood of the identity. The measure of the resulting rectangle times the compact open tail subgroup can be computed both by the hypothesis on boxes and by the product measure. The product of the local volumes is positive and finite. Cancelling it gives volume one for the tail subgroup.

The tail centralizer embeds into the full centralizer with identity components at all retained factors. Hence it is commutative, and its Haar measure is right invariant. Choose a compatible quotient measure by `compatibleMeasureExists`. Apply `massWeightedTwistedOrbitalIntegral_splitValueBox` with ambient scalar one and the computed volume. Surjectivity of the enumeration identifies the centralizer boxes, and `Fintype.prod_equiv` reindexes the test and both products of local factors.
