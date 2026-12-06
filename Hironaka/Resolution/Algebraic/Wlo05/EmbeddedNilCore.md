# The core lemma of the smooth case, and the empty succession

Module `Hironaka.Resolution.Algebraic.Wlo05.EmbeddedNilCore`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

In characteristic zero, `CoreAt k n` asserts that the mark-one tower sequence on an empty-boundary triple of dimension at most `n` begins with a center containing a generic point of the support, if the defining ideal is nonunit and its closed subscheme is smooth. The dimension-zero case is void. `coreAt_succ` works on a surjective open-immersion coproduct with a maximal-contact hypersurface. If `Zminus1` is nonunit, it is the first center and contains a selected generic point. Otherwise the ideal restricts nontrivially on every component of the hypersurface, and the smooth closed-embedding identity reduces the claim to the lower stage. Smooth surjective functoriality and the image of generic points under the cover descend the conclusion.

`core_bmoOneRun` uses the equivalence of smoothness and regularity here to obtain the dimension-free first-center result from stalkwise regularity of the quotient. `bed_eq_nil_of_smooth` then gives the empty `BED` sequence when the original closed subscheme is smooth and the original boundary is empty, by the component-isolation invariant. It is the modified `BED` run that is empty, not necessarily the initial mark-one run.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/EmbeddedNilCore.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
