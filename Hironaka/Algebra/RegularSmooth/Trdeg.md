# The rank of the Kähler differentials of a separably generated field extension

Module `Hironaka.Algebra.RegularSmooth.Trdeg`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field extension K/k with a separating transcendence basis s, `rank_kaehlerDifferential_eq_trdeg_of_isSeparable` gives dim_K Ω_{K/k} = trdeg_k K, with dimensions interpreted as cardinals. The differentials of the chosen variables form a basis over the polynomial algebra k[s]; localization gives a basis over k(s), and separable algebraic extension from k(s) to K is formally étale, transporting the basis to K.

For k perfect and K/k essentially of finite type, existence of a separating basis gives `rank_kaehlerDifferential_eq_trdeg_of_perfectField`. For a separable algebraic extension, `subsingleton_kaehlerDifferential_of_isSeparable` gives Ω_{K/k} = 0 by formal unramifiedness.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/Trdeg.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
