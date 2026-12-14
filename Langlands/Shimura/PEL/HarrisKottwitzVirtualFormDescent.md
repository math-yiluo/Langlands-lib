# Descent of a normalized pairing

`FormLaw` records the transformation of a pairing under one step of a map and under one full period. For two pairings with the same factors, `FormLaw.ratio` proves that the ratio of a value of the first to any nonzero value of the second is fixed under the corresponding iterate of the field automorphism. The proof propagates the initial ratio through successive steps and cancels the period by the two period identities.

For a frame $\eta$ and an operator $F$ from the dual space to the original space, `normalized_law` gives these identities for $\eta(x)(F\eta(y))/d$, assuming the displayed compatibilities of the frame and operator and the scalar equation. In `FormLaw.descend` a comparison with a nonzero form over the smaller field then puts each normalized value in that field, provided its image consists exactly of the periodic elements. Bilinearity follows by injectivity of the coefficient embedding.

In finite dimension the descended form is perfect if the frame is injective with spanning image and the operator is surjective. A functional in the left kernel vanishes on the operator applied to the frame, hence vanishes everywhere. Alternation descends if evaluation against the operator is alternating.
