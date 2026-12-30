# The orbit quotient measure in inversion coordinates

This module derives a change of variables for the orbit integral of a whole cell in the geometric lemma calculation of AGIKMS §4.3, pp. 84–86. The quotient here uses the kernel of the intermediate stages retraction. Keeping its prescribed measure allows a single scalar to serve for every section and evaluation point.

The ambient kernel and intersection identifications of `ParabolicOrbitHaarTransport` carry the multiplication homeomorphism `radicalChart` to `nestedChart`. Its second factor enters by the homomorphism `nestedSection`. Consequently `factorQuotientHomeomorph` identifies the inversion subgroup with the actual left quotient (`quotientChart`).

`rootEquiv` matches block inversion coordinates for the stable sort with individual inversion roots, using the equality between the cell permutation and the block permutation. `kernelPoint` and `quotientPoint` use these coordinates. In the p-adic field case `kernelPoint_val` computes the resulting ambient matrix as `inversionRadical`. The proof compares the matrix entries under the two choices of topological data using the coordinate formula.

For an additive Haar measure on a second countable locally compact Hausdorff topological field, `quotient_eq` expresses the supplied compatible quotient measure as a nonzero nonnegative real multiple of the pushforward of the product of that measure by `quotientPoint`. Indeed, transporting product measure to the inversion subgroup gives a right invariant measure, finite on compact sets and positive on open sets. Apply `IsCompatible.exists_eq_smul_map_factorQuotientHomeomorph` and use invariance of product measure under the reindexing by `rootEquiv`. This comparison does not fix a numerical value for the normalization factor.
