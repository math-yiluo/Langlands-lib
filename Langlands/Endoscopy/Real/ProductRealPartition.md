# Partition of the oriented spectrum

Fix a section matching a discrete real sum, a compact Cartan with positive system, a frame with linearly independent coordinate forms, and Haar measure. Assume `IsConnectedRealPoints`. The support of a representation consists of all genuine cover characters with a discrete occurrence for that representation. `Frame.IsOrientedSupport` ranges over the distinct supports of the oriented family.

Each support is a free transitive real Weyl orbit. Indeed, a witnessing weight lift is free by regularity and the other occurrences are its translates by `occurrence_iff_translate`. Translating back proves freeness at any point. Thus two supports containing the same point coincide. Every oriented exponent has a weight lift in precisely one support, with existence from `realize_oriented`. None of these facts requires connectedness of the compact Cartan.

Suppose now that the compact Cartan is connected. By `OrientedFamily.differential` any occurring character has differential equal to the weight form of an oriented exponent. The Cartan exponential covers the group in this case, so `eq_rhoCoverCharacter_of_isRhoCoverDifferential` identifies the character with the weight lift. Conversely, equality of weight lifts forces equality of exponents by `ellipticCharacter_inj`.

It follows that `orientedSupportEquiv` identifies the oriented spectrum with the disjoint union of all supports. Choosing a Weyl origin in each gives `orientedPartition`. If the degree is $2(m+1)$, `card_orientedSupports_mul` and the parity count in `ProductRealParametrize` give

$$
\#\{\text{distinct supports}\}\cdot |W_{\mathbb R}|=(m+1)!\,2^m.
$$

This counts sets of occurring characters and does not use uniqueness of a representation with given support.
