# The singular locus and its ideal sheaf

Module `Hironaka.Algebra.RegularSmooth.SingularLocus`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme X, `Scheme.singIdeal` is the vanishing ideal sheaf of the closure of the nonregular locus. It is radical by the vanishing-ideal description of the radical (`radical_singIdeal`), and `singIdeal_eq_top_iff_isRegular` says it is the unit ideal sheaf exactly when X is regular: its support is empty iff the singular locus is empty.

For X locally of finite type over a perfect field, `singularLocus_eq_compl_smoothLocus` identifies the singular locus with the complement of the smooth locus of the structure morphism. Thus it is closed and is itself the support of the singular ideal. If X is reduced, the regular locus is dense by density of the smooth locus; if X is integral, its generic point is regular (`isRegularAt_genericPoint`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/RegularSmooth/SingularLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
