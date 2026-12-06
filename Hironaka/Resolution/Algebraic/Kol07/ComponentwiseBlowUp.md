# The componentwise blow-up lemma

Module `Hironaka.Resolution.Algebraic.Kol07.ComponentwiseBlowUp`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.isBlowUp_composite_ofCenters` identifies the composite of the blow-ups of successive pullbacks of a finite list of ideals (the i-th centre is the i-th ideal pulled back along the earlier blow-ups, `center_ofCenters`) with the blow-up of their product, by the universal property. Induction uses composition of blow-ups and preservation of invertibility of the first exceptional ideal along the later stages (`isInvertible_comap_stageMap`). `exists_iso_last_ofCenters` identifies the final schemes by the unique morphism over X; no disjointness is needed for this comparison.

For a regular closed subscheme on a Noetherian space, the stalk ideal of its defining ideal Z is prime on its support, so exactly one reduced irreducible component passes through each point there and has the same stalk ideal. Consequently the supports of the component family are pairwise disjoint, each component is irreducible and regular (`irreducibleSpace_subscheme_componentFamily`, `isRegular_subscheme_componentFamily`), and `prod_componentFamily_eq` identifies the product of those ideals with Z. This gives `isBlowUp_composite_componentwiseSeq` for the sequence of its irreducible components. `exceptionalDivisor_comap_eq_prod_componentwiseSeq` pulls back the exceptional ideal of the single blow-up to the product of the successive exceptional ideals transported to the last stage. Each of those pulled-back ideals is the total pullback of the original component ideal, so their supports are disjoint (`pairwise_disjoint_support_exceptionalAt_componentwiseSeq`). See [Sta, Tag 080A] and [Hau14, Definition 4.4].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/ComponentwiseBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
