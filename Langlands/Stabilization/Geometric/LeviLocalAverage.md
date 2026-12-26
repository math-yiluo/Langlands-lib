# The normalized average over the completions

For the induction coordinates in Arthur, *A stable trace formula I*, §1, pp. 13–14 and §2, pp. 30–34, the compact average should have mass one, while the scale of each radical measure must be preserved. This module gives a formula over the products of the original local groups for `Integration.value`.

`compactMap` takes a tuple in the local compact subgroups to the tuple of their images in the localized components. The height calculation for `LocalIwasawa.product` puts the result in the required subgroup. The definition of the product subgroup gives surjectivity by choosing a preimage in each factor. The component homeomorphisms give continuity and injectivity, hence a closed embedding by compactness.

Normalize Haar on each local compact subgroup by the whole group. The finite product is probability Haar. Its pushforward under `compactMap` is again Haar by properness and surjectivity, and is a probability measure by measurability. Uniqueness of probability Haar identifies this measure with the compact measure used in induction. The measurable embedding formula then computes the compact average.

`LeviInduction.value_of_places` applies the integral formula for `radicalHaar` on the outside and the compact average formula on the inside. It retains the positive square root of the modulus of the Levi action on the radical. There is no exchange of integration order. The statement uses the radical cells input of `Integration.value` and the specified local Iwasawa data and Haar measures. It computes this average for every source height point and target test, without asserting that a given relation of constant terms realizes it.
