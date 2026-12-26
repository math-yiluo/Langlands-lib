# Conjugation and the filtration on the reduced building

`characterMoyPrasadBuildingTopology` proves `CharacterMoyPrasadBuildingTopologyStatement` by combining `characterMoyPrasadTopology` with `characterMoyPrasadDescent`. The first result treats the rational intersections of Moy and Prasad (1996), §3.2, within a lifted apartment. The second identifies these intersections at both weak and strict depths with the corresponding terms of `P.characterCentralizerFiltration hP` in the apartment.

## Transport of the filtration

`HasMoyPrasadTopology.conjugate` maps both families by the same inner automorphism. Its underlying homeomorphism is the composite of left translation by \(g\) and right translation by \(g^{-1}\). Applying it to the two neighborhood bases gives bases at the identity because it fixes the identity. It preserves openness and compactness. Membership by union and constancy on intervals pass to images, so every jump after conjugation was already a jump before conjugation. For normality, the image of a normalizer normalizes the image subgroup. For the pro-\(p\) assertions, `IsProPSubgroup.conjugate` uses the induced topological group isomorphisms.

By `exists_smul_apartmentMap`, the given point has the form \(g\cdot x\) with \(x\) in the distinguished apartment. Choose `P.unramifiedApartmentLift` and use the two descent equalities at every depth. The apartment and action formulas for `characterMoyPrasad` and `characterMoyPrasadPlus` now give the result by the conjugation lemma. `characterMoyPrasad_zero` identifies the parahoric.

## Transport of reduction

Choose the neutral model and quotient given by the lifted apartment theorem. Transport the relative component data and special fibre quotient by `G.innerIso g`. This composes the generic identification with the inner automorphism and leaves the special fibre quotient unchanged. By `rationalPoints_map_innerIso`, the new neutral integral points and radical preimage are precisely the conjugates of the original groups. They therefore equal the weak and strict zero terms at the given point. Apply `ker_parahoricReduction` to the transported quotient to identify the kernel inside its neutral integral points.
