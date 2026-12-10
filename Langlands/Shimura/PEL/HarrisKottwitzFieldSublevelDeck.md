# The level element of field precomposition

The frame of a Harris point over a geometric field test can be moved by monodromy while its coarse orbit stays fixed. `cmFieldFrameMonodromyLevelElement` uses this fixedness to choose an element of the coarse subgroup together with a proof that its right translation gives the monodromy translate. The subgroup element is taken in the original opposite group via the Hodge similitude equivalence.

`representedCMFramedSublevelMap_comp_inclusion` applies the transporter comparison to the morphisms given by `representedCMFieldFramedSublevelMap`. The transporter of a level inclusion is the identity, so using one frame at all finer levels yields compatible represented lifts.

`representedCMFramedSublevelMap_precomp_comp_deck` compares precomposition by a field automorphism fixing the coarse point to the deck action at any normal finer level. Precomposition first translates the frame by the coarse monodromy element. The deck arrow then acts by its inverse, so the composite returns the original lift. The two formulas apply to the same polarization and numerical data.
