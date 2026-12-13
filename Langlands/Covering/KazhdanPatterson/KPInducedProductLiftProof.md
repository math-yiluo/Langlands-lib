# Character lifting for an irreducible induced product

The theorem `kpInducedProductLift` proves `KPInducedProductLiftStatement` following the full-group case of Zou, *Local metaplectic correspondence and applications* (2023), Propositions 3.4 and 3.10(1), pp. 10–11 and 13–14. It applies the comparison lemma `with_inputs` to three theorems.

* `kpStarBlockCompatibility` gives the block compatibility of the corrected star (Lemma 3.5).
* `kpMetaplecticTensorCharacter` evaluates the metaplectic tensor product character on the determinant-power subgroup (Corollary 2.4).
* `kpCoverInducedCharacterFormula` gives the character formula for parabolic induction on the cover. Here both universe parameters are zero.

Choose the comparison of the block cover with the covered Levi and the metaplectic tensor product witnessing `IsKPInducedProduct`. The factor lifting hypotheses give admissibility of the factors, hence also of the tensor product and its induction. Transport admissibility and character values through the isomorphism with the specified genuine representation.

Use the block compatibility twice. First, `InducedLift.ratio_blocks` factors the coefficients of the lifting sum. Second, for a Levi class representative of the power, conjugate the star by the section lift of the same conjugator. The conjugation law and block compatibility identify this conjugate with the image of the tuple of block stars in the covered Levi. Its character value is the product of the block values times the ratio of local degree factors by the tensor character formula. The covered induction formula therefore gives the expansion required by `InducedLift.of_expansion`. That lemma uses the given linear equivalence and the block lifting identities to finish the comparison, including the normalization of the two characters.
