# Transporting an apartment reflection to a chart

`Chart.exists_reflection_of_jump_in_apartment` treats a chart position for which one conjugation by $g$ simultaneously realizes the lattice comparison, realizes the fixer comparison and carries the reference maximal split torus to the specified torus. The torus isomorphism identifies the relative roots. The inverse adjoint action of $g$ carries the rational vector back to the corresponding weight space by transport of the differential. `KPLatticeAt` transfers membership at zero and nonmembership at all positive rational depths.

Apply `LieFiltrationData.exists_sharp_reflection_of_jump` in the reference apartment. Transport of normalizer points intertwines the Weyl actions and preserves centralization of the character kernel. It remains to check membership in the chart's `reflectionGroup`.

For this last step `sharpFixer_le_reflectionGroup_comap` works generator by generator. Every root fixer lies in the sharp fixer, hence in the compact stabilizer. Conjugation carries the stabilizer condition to the comparison point, where `KPFixerAt` gives the chart fixer condition. It also carries the root element into a root subgroup for a nonzero transported character, so the adjoint action minus the identity is nilpotent. These are exactly the two conditions on a generator of the chart subgroup.
