# From the shifted stabilizer tori to the ambient tori

For the character comparison in Waldspurger IV §5.4, the shifted rational Lie point lies in the Lie algebra of the neutral fixed group of a finite order automorphism. `ShiftedClass.TorusPlacement` records two tori over the ground field. The first represents the full Lie centralizer of the shifted point. The second represents the centralizer of the first torus in the ambient group. Both are maximal in their respective groups.

`exists_torusPlacement` obtains regularity of the shifted parameter from `diagramLeviShift`. Membership of the shifted base point in that class and `regularToralStabilizer` give the first torus. `fixedTorusCentralizer` then supplies the second for any connected reductive ambient group and the indicated fixed group inclusion.

## Map of complexes

The first torus centralizes itself. This gives `intoTorus` by factorization through the second torus. On geometric points `mem_lower_iff` identifies the image of the first torus with the stabilizer `lower` used in `ShiftedAbelianLift`.

Choose an ambient simply connected derived cover and a map from the upper Levi to the cover making the square with the lower Levi commute. `TorusPlacement.inclusion` constructs the inclusion of the two shifted stabilizers into the ambient abelianization of `AmbientTorusComplex`. Naturality under scalar extension and the covering square give the required compatibilities of the maps of groups. Surjectivity of the first torus onto the lower stabilizer reduces torus containment to `intoTorus_comp`. The preimage construction of `AbelianTorusInclusion` gives the degree-zero map. `inclusion_torus` verifies that the degree-one map on the geometric points of the first torus is precisely the map induced by `intoTorus`.
