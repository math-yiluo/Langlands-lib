# Realization of Gram matrices by block-diagonal frames

`SimilitudeModel.ambientStandardLevi C P` is the group of componentwise block-diagonal matrix units for `P`, using the full ambient linear group. Its preimage under `C.matrixUnit` is the corresponding subgroup of similitudes.

`SimilitudeModel.SimilitudeBlockGramRealization C` is the assertion that if the Gram unit `C.frameGram h` of an ambient frame is block diagonal, a block-diagonal frame has that same Gram unit. In terms of the standard Hermitian forms, the assertion restricts a given ambient congruence to a congruence that preserves each block. Paired blocks contribute hyperbolic summands. In each component fixed by coefficient conjugation, the reversed block order leaves at most one self-paired block, where Witt cancellation identifies the complementary forms.

The assertion isolates the block refinement of the change of Gram frame in Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), Proposition 2.5.3, pp. 61–62, used for the Levi comparison in Clozel, *The fundamental lemma for stable base change*, Duke Math. J. 61 (1990), Lemma 2.12, pp. 267–268.
