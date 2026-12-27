# Computing the occurrence pairing from the support

Fix the Cartan frame, the orthogonal section, a reference signature $z$, the Haar measure on the norm-one subgroup `R.zeroGroup` and the orthogonal blocks. This construction reads the relative character of an oriented class from its discrete support. The comparison uses a discrete parameter presentation and a rotation model with a compact Cartan whose subgroup is preconnected. In this setting `Frame.compact_zeroGroup` gives `R.zeroGroup = ⊤`.

## Sorting the exponents

`sortedSigns` pulls the reference signs back along the permutation sorting the absolute values of a given integral exponent, using `chamberOrder` to identify the indices with the planes. In `Chamber.sort_exponent` the sorting permutation of a placed chamber exponent is exactly the permutation of the placement. After composing with this permutation the absolute values are the strictly increasing weights, so the tie condition in `Tuple.eq_sort_iff` is vacuous. This gives `Chamber.sortedSigns_exponent`. The argument permits one zero weight.

`Frame.exists_supportExponent` takes a representative of an oriented class and uses its defining occurrence. `supportSigns` sorts the absolute values for one such exponent. For any oriented exponent whose lifted character is in the support, `spectralSigns_of_mem` expresses it by a placement in the chosen parity using `OrientedSpectrum.iff_move`. The support of the placement class contains that same character by `classPartition_mem`. The supports coincide by `IsOrientedSupport.eq_of_mem`, so their classes are equal. The placement formula and the sorting computation identify the signs. Thus `spectralSigns_eq_supportSigns` holds, and `supportSigns_bijective` follows from the spectral equivalence.

## Ordering the centralizer

`SignBlock.OrderedPresentation` specifies an oriented exponent with strictly increasing absolute values, an elliptic lift and the centralizer presentation for that exponent. `OrderedPresentation.nonempty` uses the unpermuted placement and the existence theorem for a presentation. Its `label` is the relative character in the given occurrence coordinates.

To compare any such data with the chamber construction, `OrderedPresentation.signs_eq` first identifies the elliptic lifts by uniqueness. Write the ordered exponent as a placement in the chosen parity. Its sorting permutation is the identity, so `Presentation.reindex_move` identifies the two sign maps. This argument keeps the freedom to change the sign at a zero weight. `OrderedPresentation.label_eq` compares the labels on every component by lifting it to the parameter centralizer.

## The support formula

`Frame.supportPairing` pairs `supportSigns` with the label from a choice of ordered presentation, requiring only evidence of its existence. By `rotationPairing_eq_supportPairing` every spectral construction with the fixed data above yields this function. In particular the chamber, reference placement, rotation model, complex chart and presenting conjugator can vary subject to the hypotheses. `supportPairing_of_mem` allows any oriented exponent in the support and any ordered presentation in the computation. The formula is derived from the real Weyl support partition and the sign description of the centralizer. It does not assert invariance under changing the frame or reference signature, or identify a Whittaker datum.
