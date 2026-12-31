# Recovering chamber signs from rational radical points

Fix a maximal split torus of a connected reductive group and a cocharacter
of that torus. For each relative root, `positive_iff_rootPoints_le` tests
strict positivity of its pairing with the cocharacter by containment of
all rational points of its root subgroup in the dynamic unipotent radical.

The forward implication follows from `RelativeRoot.subgroup_le_dynamicUnipotent`.
For the converse, a nonpositive pairing puts the whole root subgroup in
the parabolic for the negative cocharacter by
`RelativeRoot.subgroup_le_dynamicParabolic_of_nonneg`. The intersection
of that parabolic with the original radical is trivial by
`Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic`.
This contradicts the nonidentity rational point supplied by
`RelativeRoot.exists_rootPoint_actual`.

For any subgroup of the rational points, `radicalRootSet` collects
the relative roots whose rational root groups it contains.
`RealizesRootSet.mem_radicalRootSet` identifies this set for a dynamic
radical with the preimage of the realized chamber on relative roots.
The sign and image conditions are those of `WallDirections`. Under
`ApartmentRootImage`, each root vector comes from a relative root.
The test therefore recovers membership in a realized chamber for each
such vector. Outside the root set both chambers are empty. This proves
`RealizesRootSet.eq_of_points`. Applying the point identification in
`DynamicChamber` gives `SchemeParabolic.IsDynamic.injective`, the
distinctness condition of `ChamberGeometry`.

In the other direction, equality of the positive sets implies equality
of the dynamic unipotent subgroups by `relativeRootSignInclusions` in
both directions. Applying the sign test to the negative of each root,
which is a root by `relativeRootNegation`, gives equality of the
nonnegative sets. The parabolic part of `relativeRootSignInclusions`
then gives equality of the dynamic parabolic functors. In
`SchemeParabolic.IsDynamic.iso_of_signs`, uniqueness of a representing
object yields an isomorphism over the ambient group with any Levi chart
representing the second parabolic.
