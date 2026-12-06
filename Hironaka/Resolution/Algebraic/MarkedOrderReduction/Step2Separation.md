# Step 2 of marked order reduction: separating the cosupport from the nonmonomial part

Module `Hironaka.Resolution.Algebraic.MarkedOrderReduction.Step2Separation`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a characteristic-zero marked triple, `sepOrder` is the finite maximal order s of N(I) on the locus where I has order at least the mark m. `sepOrder_eq_zero_iff` says that s vanishes precisely when that locus misses the support of N(I). `sepIdeal` is N(I)^m + I^s; for s > 0 and an input in `BMOClass n m`, `maxOrd_sepIdeal_le` bounds its maximal order by ms (the order of the sum is the minimum of the two scaled orders), so `sepTriple` lies in `BOClass n (m·s)`. This uses no result of Step 1.

`step2Round` applies the supplied BO assignment at ms. `weakTransformSeq_step2Round` expresses the weak transform of the separating ideal at each stage as the sum of the m-th power of the mark-s transform of N(I) and the s-th power of the mark-m transform of I. The round is of order at least s and m for the respective factors. At the end, the order of the sum is below ms, so wherever the transformed I still has order at least m, the transformed N(I) has order below s. The equality of transformed nonmonomial parts and order antitonicity give `sepOrder_step2Triple_lt`.

`step2` repeats these rounds until s = 0, preserving the order-≥m condition and never using an empty center. `sepOrder_induced_step2_eq_zero` and `disjoint_cosupp_induced_step2` state the resulting separation for the final marked triple.

The last lemmas prepare Step 3: when s = 0 the order-≥m locus lies off the support of N(I) (`setOf_le_ord_subset_compl_support_of_sepOrder_eq_zero`); off that support the stalks, hence the orders, of I and M(I) agree (`stalkIdeal_eq_monomialPart_of_notMem_support`, `ord_eq_ord_monomialPart_of_notMem_support`), and so do their restrictions to an open subscheme avoiding it (`comap_ι_eq_monomialPart`); and the order-≥m locus of M(I) lies in that of I, since I ⊆ M(I) (`setOf_le_ord_monomialPart_subset`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/MarkedOrderReduction/Step2Separation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
