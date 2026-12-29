# Cartan pairing and unit volumes in both orientations

`RootSpectrum.UnitRays` prescribes the unit vector volume test on the negative of each oriented root direction, using the spectral block of that direction. This is an internal normalization criterion for the rank one reductions of AGIKMS v3 §§2.1–2.3 with the measures of §1.7 (pp. 24–25).

The Cartan involution sends the exponential of a ray space onto the exponential of the opposite ray space. Indeed the algebra involution takes each root space into its negative root space, and Cartan acts on exponentials by the negative of that algebra involution. For Cartan-paired bases the same calculation sends each exponential basis vector on the ray to an exponential basis vector on the opposite ray. The vector cannot have weight zero because the zero ray space vanishes.

`RootBases.VectorVolume.cartan` composes the witnessing homomorphism with Cartan. It remains an embedding on the upper subgroup, both ranges are exchanged, and the compact Weyl element is fixed. The same parameters witness the same length or area. Separately, `dual_iff` checks that dualizing the spectral block leaves this test unchanged.

`SplitCharts.unitRays` uses `RealizedAt.dilate_unit` in a direction positive at the base chamber. For a negative direction it applies that result to the opposite direction and uses Cartan pairing of `unitBases` and the spectrum duality law. This requires nonzero coordinate scale. Finally `UnitRays.chamberVolumes` applies the two oriented tests to adjacent chambers, identifying the reverse spaces and exponential sets via the crossing formulas for the identity lifts. This supplies the pair of numerical conditions used by `Wall.RootMap.real_measured` and `complex_measured`.
