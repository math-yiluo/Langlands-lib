# Opposite Iwahori contractions for the two parabolics

`sourceRadical_hasOppositeIwahoriContractionBasis` uses the cofinal
principal congruence subgroups and their block Iwahori factorizations.
A block scalar with strictly ordered valuations contracts the upper
radical. The inverse-transpose comparison gives contraction of the
opposite radical and relates the two orders of the factorization.
The upper and lower block triangular descriptions also give the trivial intersection used in `UnnormalizedRationality`, by `BlockShape.eq_one_of_mem_oppositeUnipotentSubgroup_of_mem_parabolic`.

`targetRadical_hasOppositeIwahoriContractionBasis` transports the corresponding
construction for the permuted shape by the Weyl conjugation, which identifies
the Levi and the radicals and preserves compact open bases.
These are the contraction hypotheses in the uniform numerator theorem for
the standard compact intertwining operators.
