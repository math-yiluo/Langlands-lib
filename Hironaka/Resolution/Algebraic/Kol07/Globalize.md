# The proof of Theorem 105: the local cover, the kernel pair, uniqueness of the extension

Module `Hironaka.Resolution.Algebraic.Kol07.Globalize`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For coproducts of open immersions, `openImmersionCoprods.isOpen_range`, `openImmersionCoprods.smooth`, `openImmersionCoprods.flat`, `openImmersionCoprods_comp` and `openImmersionCoprods_isSeparated` give openness of the range, smoothness, flatness, closure under composition and separatedness. Composition refines by pulling the open summands of the second map back to the first; separatedness is checked on pairs of source summands.

`Triple.exists_finite_localCover` uses quasi-compactness to select finitely many local pullback triples from `GlobalizationData`. In characteristic zero and for a nonempty global triple, `Triple.exists_isLocalCover` takes their coproduct to obtain a surjective local cover. Under `LocalCoversFibreClosed`, `Triple.exists_kernelPair` equips its self-fiber product with local triple data for both projections. `Triple.globalizationData_isAffineScheme` supplies the data for all triples as global objects and affine triples as local objects, by affine open neighborhoods and finite disjoint unions; `Triple.localCoversFibreClosed_isAffineScheme` gives `LocalCoversFibreClosed` for these classes, the fibre product of two affine local covers being affine because the base is separated over k.

For an order-sequence assignment commuting with surjections in this class, `OrderSeqAssignment.pullback_eq_of_kernelPair` identifies both projected pullbacks with the same local sequence. `OrderSeqAssignment.globalization_unique` (characteristic zero, with `GlobalizationData` and every local triple global): two order-sequence assignments on the global triples that agree with B on the local triples and commute with surjections in this class are equal. They agree on a local cover and hence on the base by injectivity of surjective flat pullback. Over the empty scheme, `BlowUpSequence.eq_nil_of_noEmptyCenters` makes both sequences empty.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Globalize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
