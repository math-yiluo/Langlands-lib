# The common multiplier group over the Frobenius extension

`RelativeCM.upperEquivalence` identifies the similitude points over the Frobenius extension with the common multiplier subgroup of the upper product. This is the extension-field part of the unramified product comparison in Kottwitz §4, pp. 249–250 and Clozel §6.1, pp. 282–285.

The rational completion acts continuously on the extension through its identification with the $p$-adic field. At a real-subfield place, the common scalar inclusion is the inclusion of the second tensor factor followed by passage to the field coordinates. It is continuous by finite-dimensionality over the rational completion. The scalar inclusion on units has the same image as the common scalar subgroup because the scalar coordinate equivalence is surjective on units.

Applying `SimilitudeProduct.localEquivalence` to `upperProduct` now gives the topological group equivalence. Its matrix projection is `upperMatrix`, and its multipliers come from the original multiplier through the inverse common scalar equivalence. The Frobenius identity on matrices gives compatibility of the twists since the matrix projection of each positive-rank similitude model is injective.
