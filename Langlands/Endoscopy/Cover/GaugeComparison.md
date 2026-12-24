# Unique comparison for a fixed gauge

`GaugeComparison` proves `existsUnique_comparison`, the fixed-gauge step in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.8.1. The hypotheses include the torus cover correspondence, the signed correspondence, agreement of their ordinary inputs, a continuous χ-datum with its character, and a choice of Weil representatives.

Choose a bounded pair $b$ over $t_p$. By `exists_evaluation` the chosen χ-datum gives a genuine character on the pushout. Its square above a point of the torus may be computed using any universal lift of that point, since the square is constant on fibres. The negative differential of $b^2$ is trivial. Applying `evaluation_product` to the same datum twice therefore identifies the square with that of the given character on the signed cover. `GenuineCharacter.comparison` now supplies the isomorphism.

To check all the normalizations, take a second χ-datum and any bounded pair $b'$ over $t_p$. Apply `evaluation_product` to $b,b'$ and cancel the first character. This proves the required identity for the second datum. The ordinary twist for a prescribed factorization is unique by injectivity of restriction and cancellation of the bounded cochain, as recorded in `comparison_eval`.

Any competing comparison agrees with this one on the image of the universal cover by the chosen character value and the projection. Every point is a central sign times such an image, because the universal cover projects onto the base. Preservation of the signs gives uniqueness everywhere.
