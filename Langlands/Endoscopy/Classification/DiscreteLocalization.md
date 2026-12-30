# Full localization and the orbit coefficient for a matched place

Let `s` be global blocks and `M` a `PlaceMatch` with a key `x`. The global and local component spaces in this calculation are the full quotients by the block relations and the central vector. This is the convention of `AuxiliaryLocalization`. In the even orthogonal case the full quotient can be larger than `Late.components`.

`PlaceMatch.full_onto` lifts any representative of a local class by the inverse of the bijection of matched blocks. Applying `Localization.full_mk` and evaluating each coordinate recovers that representative. By `ECR.Parameter.sArthur_eq`, the local Arthur vector records the even Arthur dimensions. The matching preserves these dimensions, so `full_arthur` identifies the image of the global Arthur class with the local Arthur class.

`PlaceMatch.discreteLocalization` equips this surjection $q$ with the global Arthur class, the root number character $\epsilon$ of the supplied signed pair factors, and the prescription
$$
 y\longmapsto \epsilon(-y)\chi(-q(y))
$$
for the supplementary character at a chosen local Fourier label $\chi$. This defines the desired character independently of whether a supplementary packet tuple realizes it.

`SpectralRows.orbit_admissible` uses `Late.orbitCount`. Assume the global degree agrees with the local standard degree and the coefficient field automorphism is the identity in the classical cases. Outside the even orthogonal case the coefficient is one by definition. In that case the standard degree is even, so `GlobalPacket.evenOrbit` gives one if there is an odd block and two otherwise. Only for two do we require `Reflected` data at an index-two subgroup. The involution is then free by `Reflected.paired`, which supplies the required divisibility condition.

This is a finite component calculation motivated by the supplementary character and the two-element orbit argument of Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.12)–(7.4.15) and Lemma 7.4.2. It assumes matching data and root number signs. It establishes neither their arithmetic realization nor a global trace identity on the full quotient.
