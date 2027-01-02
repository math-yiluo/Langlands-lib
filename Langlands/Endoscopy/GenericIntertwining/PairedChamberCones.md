# Integral chamber cones for paired block flags

`PairedChamberConesStatement` supplies the `ChamberCones` hypothesis of `AdjacentFaceStatement` for the split symplectic, split odd special orthogonal and quasi-split unitary matrix models over a p-adic field. It applies at every standard flag given by cuts, with either parity of the unitary dimension and a quadratic extension of the base field with its specified tower over the p-adics. The universes of the base and extension fields are independent.

Fix the standard Levi and the integral split center of the corresponding dual Levi. For each parabolic with this Levi in `parabolicsWithLevi`, take the cone of directions in the split center for which every nonzero matrix entry of every element of the parabolic has row exponent at least its column exponent. The statement asserts two facts.

* These cones cover the integral split center.
* Each cone consists exactly of the directions where every restricted nilradical weight of that parabolic has nonnegative value.

This is a matrix formulation derived for the adjacent regularity argument in AGIKMS v3, Proposition 1.7.2 and §A.6. The common-face calculation needs weak inequalities, including directions on several walls. Paired coordinates allow the split central directions to be ordered by flags, and coroot signs compare matrix exponents with the weights appearing in normalization. The even orthogonal models have separate flag and component conditions and are outside this statement.
