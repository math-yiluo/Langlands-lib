# Product fibres on integral points

`CoverProduct.integralFibers` transports `sectionCoordinates` to the integral subgroups of a compatible pair of model maps. Reduction is natural, so the maps take first congruence subgroups into the first congruence subgroup of the target, which is closed under multiplication.

For a target point in that subgroup choose its integral section. Naturality of the generic point maps identifies the two product equations. Injectivity of the integral point map guarantees the converse and gives uniqueness of both components in the section description. This gives the equivalence `integralPairs`. Finally `ModelReduction.first_iff` converts the two identity reductions to membership in the actual first congruence subgroups.
