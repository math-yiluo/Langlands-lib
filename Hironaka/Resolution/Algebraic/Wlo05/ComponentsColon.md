# Products of pairwise disjoint components and their colons

Module `Hironaka.Resolution.Algebraic.Wlo05.ComponentsColon`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`support_finset_prod_eq_sup` expresses the support of a finite product as the union of the supports. Thus products over two subfamilies with disjoint supports across the subfamilies are comaximal (`prod_sup_prod_eq_top`). Within a pairwise disjoint family the product equals the intersection (`prod_eq_inf_of_pairwise_disjoint`). If each member is the reduced ideal of its support, `vanishingIdeal_iSup_support_eq_prod` identifies the reduced ideal of the union with the product. For a decidable selection `P`, `colon_prod_filter` then divides the product by the reduced ideal of the union of the selected members, giving the product of the unselected members. It factors the original product into the two comaximal subproducts; reducedness is used on the divisor of the colon.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Wlo05/ComponentsColon.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
