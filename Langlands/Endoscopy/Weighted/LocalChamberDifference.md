# Height differences on a local Lie orbit

The height block of `LocalLieFamily` reads Iwasawa heights at representatives of left stabilizer cosets. To use `BasedFaceHeights` one needs the differences to be measurable on the quotient. This can be proved directly from the two transformation laws of local parabolic heights.

`chamberHeight_levi` shows that left multiplication by the image of $m$ in the Levi adds the lift of its valuation height to every chamber vertex. The proof applies `LocalParabolic.height_mul` followed by additivity of the lift. Since the class stabilizer lies inside the Levi, any difference of chambers is left invariant under it. Thus `orbitDifference` descends to the quotient. Reading this descended function at the selected representative gives the original difference by `Quotient.out_eq`.

On the right, multiplication by the open subgroup of integral points preserves every chart height. The descended difference is therefore locally constant by `locallyConstant_of_open_right`. The orbit test is measurable by invariance of the lattice under the same subgroup. Multiplying by the fixed discriminant and arbitrary class coefficient gives the measurable density. Together these prove `measurableDifferences_localBlock` for the actual quotient spaces with their Borel structures, without any assumption on the choice of representatives.
