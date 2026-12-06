# Clauses (1)–(3) of Kollár's Theorem 36 for the resolution functor on the class

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Here X is a k-scheme, k a field of characteristic zero, X → Spec k locally of finite type, and `X.IsReducedEquidimensional k` (this library's class: X is reduced and its smooth locus over k is smooth of a single relative dimension; the components of X may meet).

For such an affine X, `theorem36_BRAffine` proves the three clauses of [Kol07, Theorem 36] for `BRAffine k X`: the composite of the last stage with X → Spec k is smooth, the composite X_r → X is an isomorphism over the smooth locus of X, and the preimage of the complement of the smooth locus is the support of a simple-normal-crossings divisor family on X_r. Nonempty X is handled by an admissible embedding of codimension at least two and the isomorphism of last stages after deleting empty blow-ups. For empty X the local criteria are applied to the empty cover.

`theorem36_BR` gives the same three conclusions for `BR k X` when X → Spec k is moreover quasi-compact and separated. By `BR_pullback_finiteAffineCover_f` (the descent of [Kol07, Proposition 37]), the pullback of `BR k X` along a member of the finite affine cover is the pullback of `BRAffine k` of the cover scheme ∐ Uᵢ along the summand inclusion, and by `preimage_smoothLocus_finiteAffineCover_f` the smooth loci correspond. The affine clauses on ∐ Uᵢ restrict along the open summand inclusions and the clauses are local on the base. `BR_smooth_last_of_class`, `BR_isIso_over_smoothLocus_of_class` and `BR_exists_snc_support_of_class` state them separately for `BRFunctor k`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Theorem36Assembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
