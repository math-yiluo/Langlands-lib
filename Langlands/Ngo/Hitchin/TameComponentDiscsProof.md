# Proof of the comparison under tame inertia

`tameComponentDiscs` proves `TameComponentDiscsStatement`. It constructs
the map from the adapted frames and verifies the local comparisons used
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.8–4.9.1
(pp. 67–69). The product decomposition of the Picard kernel is a separate
step.

The adapted evaluation extends the regular chart. The finite flat cover
and its étale regular part give the curve properties of the marked
normalized component. Represent the unit restriction along its projection
and use the canonical power coordinates. The deck-compatible evaluation
induces the chart map on this component. Simple transitivity on the regular
open gives the isomorphism there. Affineness and smoothness of the source
come by base change. Affineness of the target follows from the fixed group
construction.

For a geometric point fixed by a deck transformation of the component,
its image on the split cameral cover is fixed as well, by `deck_comm`.
`MarkedSplitCameralProof.fixed_pow` shows that raising this transformation
to the order of the Weyl group gives the identity. Good characteristic
makes that order a unit over the geometric field and on the geometric
curve. This bounds elements fixing geometric points even when the order
of the whole component stabilizer is not a unit. With geometric
connectedness of the fibres of the unit restriction,
`TameInertia.induced_fixed_smooth` and `tameInertiaNorm` give smoothness
of the target and the neutral norm data.

Now `SplitComponent.hasGenericDiscComparisons_fixedMap` uses
`discNormalization` and `SplitComponent.componentPresentation` for the
chosen component and the same adapted frames. Together with the regular
isomorphism and smooth affine groups, `cameralPicardDiscsOfGeneric`
turns the resulting generic agreements into the required disc maps.
Finally `fixedGroup_finiteEtaleSections` applies when the fixed torus
is finite and formally unramified.
