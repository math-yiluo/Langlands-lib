# One archimedean factor of the division adelic group

The local comparison in Clozel's *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)* (1991), Lemma 4.5, uses the twist at one real place of the base of the CM extension. The factor at this place is over the corresponding complex completion of the CM field.

`AdelicGroupPoints.placeProduct` is the decomposition `TraceFormula.adelicPlaceDecomposition` used for restricted tensor products of adelic tests. Its factors are the chosen completion's point group and the kernel of projection to that completion. The complementary component of an adelic point agrees with its coordinates at every other place. The coordinate extensionality theorem therefore determines that component from those coordinates.

For the division group, `divisionAdelicInvolution_placeProduct` identifies the twist with the two factors' twists at any archimedean place. Complex conjugation fixes the place because it preserves the absolute value of its complex embedding. The local formula for the adelic involution then shows that the twist preserves the one-place insertion and the kernel of projection. The finite-place formulas show that the twist of the insertion has identity at all finite places.
