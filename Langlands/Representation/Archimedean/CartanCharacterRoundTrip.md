# The character round trip on a Cartan chart

`IsCartanCharacterTranslation` relates two functions on the group along a translated Cartan chart. At every chart point there must be a locally conjugation invariant test function whose restriction represents the first function times a finite sum of exponentials near that point in the chart. The central derivative of the representative must give the second function there.

`IsRegularCartanChart.character_roundTrip` starts from local representatives satisfying the central equations at a parameter $\Lambda_0$. The first translation uses the negatives of the indexed weights and the second uses the original weights. Both apply the primary polynomial of order equal to the Weyl group order to a central element. On the finite lists of possible shifted parameters the central elements must have values one on the desired orbit and zero off it. The intermediate parameter has injective Weyl orbit map. The theorem assumes the unique downward weight condition `IsUniqueWallShift` and reciprocal coefficients on matched weights.

The result on the chart is the original function multiplied by the order of the stabilizer of $\Lambda_0$. To prove it, `exists_invariant_numerator` supplies the smooth section for the original function. `numerator_translation` computes the evaluations of each successive section by the radial identity. Evaluating radial symbols gives the parameter characters, so `cartanRadialTranslation_roundTrip` applies. Finally the regularity of the chart makes every factor in the common denominator nonzero, allowing cancellation.

This is a local consequence of the radial equations and the smooth section identity. It assumes the two translations and makes no global assertion about realizations by representations.
