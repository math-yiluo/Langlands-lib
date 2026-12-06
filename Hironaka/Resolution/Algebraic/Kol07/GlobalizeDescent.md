# The proof of Theorem 105: the descent along a coproduct of open immersions and the extension

Module `Hironaka.Resolution.Algebraic.Kol07.GlobalizeDescent`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BlowUpSequence.exists_pullback_eq_of_kernelPair` descends a sequence along a surjective coproduct of open immersions g when the pullbacks along the two kernel-pair projections agree. Restriction to each open summand reduces the compatibility to agreement on overlaps; the glued sequence is checked on those same summands. For pullback triples in characteristic zero, `Triple.exists_isOrderSeq_pullback_eq_of_kernelPair` also descends the order-m and no-empty-centers conditions.

Given `GlobalizationData` and `LocalCoversFibreClosed` for this class, let B be a local order-m assignment commuting with its surjections. `OrderSeqAssignment.exists_globalizeSeq` descends along one cover of a nonempty global triple. A fiber product of two local covers (`Triple.exists_fibreTriple`, on which B gives the same sequence from both sides, `pullback_eq_of_localCovers`) and injectivity under surjective flat pullback show that the result restricts to B on every local cover. `OrderSeqAssignment.globalize` uses this sequence on nonempty triples and `nil` on empty ones; its characterising property `globalize_seq_pullback` is g^* B̄(T) = B(T') along every local cover g : T' → T.

`globalize_seq_of_mem` gives agreement where the local and global domains intersect. `globalize_commutesWithSurjectionsIn` compares a pair of covers after composition with the given surjection; `exists_globalization` packages the extension in the form of Kollár’s Theorem 105. The descent here is for coproducts of open immersions, not all smooth surjections.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/GlobalizeDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
