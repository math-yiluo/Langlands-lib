# A blow-up sequence is an isomorphism over the locus its centers avoid

Module `Hironaka.Resolution.Algebraic.Kol07.IsoRestrict`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Hironaka.Sequence.isIso_restrict_of_le` restricts an isomorphism over an open V to any smaller open U by base change. `isIso_restrict_comp` composes isomorphisms over an open by restricting the first map over the inverse image of that open under the second. `isIso_composite_restrict_of_centers_disjoint` applies these facts inductively: if every centre of a blow-up sequence avoids the corresponding inverse image of U, the composite restricts to an isomorphism over U, since each blow-up is an isomorphism off its centre. `isIso_eraseEmpty_composite_restrict` preserves this property after erasing empty centres using the isomorphism of last stages over the original scheme. No smoothness or order condition is required. See [Sta, Tag 02OS] and [Kol07, Theorem 35].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/IsoRestrict.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
