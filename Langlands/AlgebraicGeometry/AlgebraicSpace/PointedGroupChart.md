# A pointed chart over a local spectrum

`nonempty_pointedGroupChart_of_atlas` starts with an étale surjective
atlas of a group presheaf over a local spectrum \(S\), with source smooth
over \(S\). Pulling back along the unit gives an étale surjective scheme
over \(S\). Choose a point over the closed point and an affine open of
the atlas through its image. The inverse image of that affine open
contains an affine open \(W\) around the chosen point. The map \(W\to S\)
is étale and has open image containing the closed point, so it is
surjective. The tautological map from \(W\) to the affine chart lifts
the unit.

The base change of the affine chart to \(W\) is smooth and of finite
presentation and has a section from the lifted unit. The theorem
`SectionComponent.flatFinitePresentationOpenness` makes the union of
the fibre components through that section open. Its map to the original
group presheaf is étale, and its structure morphism is smooth. Over a
locally noetherian base it is quasi-compact because it is an open in
the product of the two affine schemes locally of finite type over the
base.

This is the pointed chart used for the fibrewise identity component in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §8.4 after
Theorem 3 (printed p. 233, PDF p. 240). The component-openness step uses
the finite-presentation theorem for schemes with section.
