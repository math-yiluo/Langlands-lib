# Corollary 89: the cosupport of the transform on the hypersurface of centers

Module `Hironaka.Resolution.Algebraic.Kol07.Corollary89`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Three lemmas prepare the corollary. `cosupp_one_comap`: the locus where a restricted ideal sheaf has order ≥ 1 is the preimage of the support. `cosupp_iSup_eq_iInter`: the locus of order ≥ c of a supremum of ideal sheaves is the intersection of the loci of its terms. `logDerivativeIter_comap_of_isClosedImmersion` (Kollár's (87.1), [Kol07, 87], along any closed immersion): for X smooth of relative dimension n over a field k and a closed immersion g : Y → X, the restriction to Y of the rth logarithmic derivative along `ker g` is the rth derivative of the restriction, proved stalkwise from surjectivity of the stalk maps and formal smoothness of the stalks.

Let X be smooth of fixed relative dimension over a characteristic-zero field, S a smooth divisor, and B an order-at-least m sequence for I whose centres are contained in the stagewise strict transforms of S. At each stage, `Hironaka.Sequence.derivativeIter_comap_pullbackStageHom_eq_iSup` restricts the sth derivative ideal of the marked transform to the corresponding stage of the sequence on S, for s ≤ m. It is the sum over j ≤ s of the (s − j)th derivatives of the marked transforms of DʲI restricted to S, with respective marks m − j. The proof restricts the stagewise derivative expansion, replacing logarithmic derivatives along the divisor by ordinary derivatives after restriction and commuting the marked transforms with pullback.

`cosupp_markedTransformSeq_inter_eq_iInter` proves [Kol07, Corollary 89]: the inverse image of the marked ambient cosupport is the intersection of the marked cosupports on S for those restricted derivative ideals with j < m. For m > 0, apply the derivative expansion at s = m − 1, use that the order-one cosupport pulls back as a support, and use the order-derivative criterion termwise; order bounds for a sum impose all the corresponding bounds. At m = 0 both sides are the whole stage. No exact-order or D-balancedness assumption is imposed.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Corollary89.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
