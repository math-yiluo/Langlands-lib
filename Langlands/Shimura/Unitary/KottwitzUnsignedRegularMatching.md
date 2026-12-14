# Unsigned regular matching

For the regular matching identities of Kottwitz (1986), §4, pp. 249–250 and Clozel (1990), §6.1, pp. 282–285, `UnsignedRegularMatching` retains finite representatives, normalized measures, association by tangent volumes, integrability and equality of the two orbital sums with unit weights. It applies to arbitrary spherical functions on the given levels.

`UnsignedRegularMatching.regular` derives the signed identity. The ordinary fibre contains the reference point, so one ordinary representative is available. The separable chart polynomials at that representative imply commutativity of its centralizer model. Commutativity descends to the common quasi-split model. The first clause of `commutativeCentralizerSign` gives every weight on both sides, including the twisted side, as one. In the absence of a norm, any index of a twisted representative would supply one, so the twisted sum vanishes.

`UnramifiedExtensionDatum.rank_pos` also records the positive matrix size forced by the compactness assumption. In size zero the integral level would be the whole group, with surjective continuous multiplier to the noncompact unit group of the base field.
