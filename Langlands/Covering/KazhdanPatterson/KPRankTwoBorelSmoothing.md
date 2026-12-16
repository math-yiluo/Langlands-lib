# Borel multipliers after spherical smoothing

`borelMultiplier` is the positive half modulus of the upper Borel times the product of the two given characters on the diagonal. The characters are group homomorphisms on the local multiplicative group. They can be nontrivial on units. `borelParameters` records their values at the chosen uniformizer.

The internal lemma `ordinarySection_of_multiplier` applies when an adelic function has this left transformation law at one finite place and is invariant on the right by the local spherical subgroup. It then satisfies `IsOrdinarySectionAt` for the uniformizer parameters. The result does not assert that the function is nonzero.

In `borelMultiplier_split`, remove the uniformizer powers from each diagonal entry. The remaining diagonal matrix is integral with integral inverse and has trivial half modulus. Its multiplier accounts for the entire difference between the given multiplier and `sectionCharacter`. For a local section the integral multiplier fixes the value at the identity by the two transformation laws. Iwasawa decomposition propagates this equality to every argument. To apply the local argument at any adelic point, factor out the projection to the chosen place. The remaining factor commutes with that local group.
