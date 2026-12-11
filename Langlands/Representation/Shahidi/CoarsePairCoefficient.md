# The Jacquet scalar for the exchange with an induced pair

`firstPastPairCoarseMixedSource` and `firstPastPairCoarseMixedTarget` read the coarse exchange in the ordered products of the varying twisted factor and the fixed induced pair. The source comparison uses `firstPastPairCoarsePairSource_read`. The target comparison uses the identification of the literal target with the ordered composite, which `firstPastPairCoarsePairTarget_read_of_integrals` gives for the convergent integrals.

`firstPastPairCoarse_scalar_mul_pullback` uses the stabilized integral graphs for the source and target forms with a common inducing pair of forms and the rectangular measures attached to the same scalar Haar measure. Transporting those graphs gives two values for the mixed pair equation. Taking the inverse image under the ordered source equivalence of a vector with nonzero Jacquet value allows cancellation. The signed coefficient times the pullback scalar is one.
