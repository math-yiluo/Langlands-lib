# Reading the induction coefficients before taking Aubert duals

`goodPartAubert` proves [GoodPartAubertStatement](GoodPartAubert.md). The proof separates two uses of `Assigned`.

First, pullback of characters along the component equivalence is a bijection with inverse given by its inverse equivalence. Multiplication by the correction character is also a bijection. Composing these with the original pairing and transporting through the occurrence equivalence gives `assigned_bijection`.

For the induction assertion, `branching_source` evaluates the weighted identity at the class of one ambient occurrence. The right side is exactly the value of that occurrence's character on the image of the component, by injectivity of the label map. At component zero, the left side gives a sum of natural multiplicities equal to one. Removing a nonzero term leaves sum zero, so this term is one and all others vanish. Substitution into the identity at an arbitrary component identifies the restricted ambient character with the unique source character.

The `TemperedSubset` hypothesis supplies injectivity of the ambient labels by injectivity of the map to the support. Transporting the label along equality of the group indices preserves injectivity. This allows the use of `branching_source` on the pulled-back packets.

For the correction character on a generator, `overlapParity_e` uses just the sum of all multisets of infinitesimal classes of the good blocks and the multiset of classes of the selected block. The [reindexing of good blocks](GoodPartProof.md) identifies the sums, and equality of the selected labels identifies the second multisets. Therefore the two corrections agree. Multiplying the tempered character equality by this common correction and using the two occurrence equivalences from `Assigned` proves the assertion for the co-tempered pairings.
