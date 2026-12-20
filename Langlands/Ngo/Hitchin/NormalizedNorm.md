# From the regular norm to marked modifications

Consider a smooth separated curve over the base and a parameter over a
field. Assume the toral map is étale on the regular locus and the splitting
cover is étale. Let $Z$ be an open subscheme of the normalization of the
Noetherian split cameral cover, containing a chosen lift of the marked pair
of coordinates. Suppose a finite group acts on $Z$ over the curve, compatibly
with an embedding into the split deck group. The action on the toral cover
is simply transitive over the regular locus and the deck sections satisfy
`DeckSections.IsSplitting`.

`hasMarkedNorm_of_regular` starts with a homomorphism from a power of the
restriction of units along `splitCurveMap` to the specialized group, together
with equality to `regularNormMap` after base change to the regular part of
$Z$. It proves `HasMarkedNorm` at the chosen mark.

For each framed modification, `lift_normalized` gives a refinement with a
lift to $Z$ over its étale piece. `FramedModification.ComponentLift.normSheets`
uses its graph as the open identity sheet. On the overlap take all deck
translates of that graph. Freeness on geometric points gives disjointness
from the identity for each nonidentity translate. The lift has the two
coordinates of the restricted frame by `ComponentLift.overlap`, so
`isNormChart_of_regular` evaluates the homomorphism in that frame.

This implements the passage from the induced torus norm in Ngô,
*Fibration de Hitchin et endoscopie*, Lemma 6.6, pp. 30–32, to the marked
classes in *Le lemme fondamental pour les algèbres de Lie*, Proposition
4.10.3, pp. 72–73. To apply `HasMarkedNorm.computes` one also needs a
right exact presentation on components and its geometric hypotheses.
