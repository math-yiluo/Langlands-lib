# The data `BD_{n,m,j}` unfolded, and the closed set `Z_{-1}`

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.Basic`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`Triple.bdClass_iff` unfolds the class for boundary clearing: dimension at most n, ideal of maximum order at most m, and a boundary member at position j. The `BDData` lemmas expose the order-m sequence, absence of empty centres, and order strictly less than m on the support of the final strict transform of Eʲ, the last by the disjointness field.

`Hironaka.BD.coe_support_Zminus1` describes the support of Z₋₁ on a Noetherian space as the union of the closures of the generic points of the given boundary support where the ideal has order at least m. Noetherianity makes the selected union finite; the definition itself is a supremum of closed sets. The support of Z₋₁ lies in that of the boundary (`support_Zminus1_le_support`, `support_Zminus1_le`). A triple's scheme is a Noetherian space (`noetherianSpace_triple`), so for a triple `mem_support_Zminus1_iff` gives this in specialization form, and `support_Zminus1_subset_cosupp` uses monotonicity of order under specialization over a characteristic-zero field. If maximum order equals m, the selection is equivalently by equality with m (`mem_support_Zminus1_iff_ord_eq`); for a D-balanced ideal of maximum order m in characteristic zero, the order at a generic point of a component of E is zero or m (`ord_eq_zero_or_eq_of_mem_genericPoints`, which holds at every point; the genericity hypothesis is unused). See [Kol07, Lemma 102] and [Kol07, Definition 83].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
