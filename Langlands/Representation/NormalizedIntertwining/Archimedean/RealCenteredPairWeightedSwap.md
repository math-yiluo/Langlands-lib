# The real centered pair swap in the weighted strip

`realCenteredPairWeightedSwap` gives a bijective real coarse swap when, for both orientations of the pair, the upper endpoint of one segment minus the lower endpoint of the other is less than \(1+|t_0-t_1|\). The condition applies on the discrete-series lattice as well. If a singleton lies at or above the upper endpoint of the first segment, `realCenteredPairWeightedBound_of_upper` verifies the bound when the first segment's length minus one plus the upper gap is less than \(1+|t_0-t_1|\).

Every inversion from the concatenated fine order to a decreasing one belongs to different segments. The endpoint bound puts the corresponding real exponent difference in the region of `realDiscreteWeightedInversion`. In the opposite direction the exponents decrease, so the half-plane result and the normalized cocycle give a bijection. Exactness in stages gives a common decreasing fine quotient for both coarse orders. The reflected quotient and the reverse-induction kernel descend this quotient to a coarse surjection, as in the off-lattice case.

The endpoint bound is preserved under reflection and exchange of the two labels. The reflected coarse surjections in the two directions transpose to injections between the original products. Their compact multiplicities are finite, so the injections are bijective.
