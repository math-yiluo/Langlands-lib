# Reduction on smooth integral models

`ModelReduction.ofSmooth` uses the actual subgroup of rational points. The injective integral point map gives an equivalence `sections` from sections to this subgroup. Transporting reduction along its inverse and the special fibre coefficient equivalence gives `reduce`. Injectivity also identifies the kernel with the first congruence subgroup. The compactness and openness assertions come from `LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof` at the integral subgroup and at depth one.

The algebra in `coordinates` is the coordinate algebra of the affine integral group. Its smoothness follows from the comparison of scheme and algebra smoothness. Both integral sections and special fibre points are represented by algebra maps from this single algebra. Compatibility with the quotient map follows from `AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom` and naturality of `Lie.pointCoordinates`.
