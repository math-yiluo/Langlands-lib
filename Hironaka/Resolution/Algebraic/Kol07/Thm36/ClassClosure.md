# Closure properties of the classes of inputs

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The file proves closure properties of two classes of schemes: `HasDisjointIntegralComponents` (reduced, with pairwise disjoint irreducible components) and `IsReducedEquidimensional k` (reduced, with smooth locus over `k` smooth of one relative dimension).

## Main results

- `HasDisjointIntegralComponents.of_isOpenImmersion`, `of_openCover_of_pairwise_disjoint` and `sigma`: the class passes to open subschemes, to a scheme covered by pairwise disjoint open subschemes in the class, and to arbitrary disjoint unions. The proofs use that a component of an open subspace is the trace of a component (`exists_eq_preimage_of_mem_irreducibleComponents`) and that a preirreducible set meeting one member of a disjoint open cover lies in it (`subset_of_isPreirreducible_of_pairwise_disjoint`). `of_isIntegral`: integral schemes are in the class.
- `HasDisjointIntegralComponents.irreducibleComponentOpen_eq`: for `X` Noetherian in the class, the open set `X.irreducibleComponentOpen Z` (the complement of the other components) equals the component `Z`. `support_irreducibleComponentIdeal` holds by `rfl`.
- `IsReducedEquidimensional.of_isOpenImmersion`: an open subscheme over `k` of a member is a member, since its smooth locus is the preimage of the smooth locus (`smoothOfRelativeDimension_of_isOpenImmersion`). `of_openCover`: a scheme with an open cover by reduced pieces whose smooth loci all have the same relative dimension `d` is a member, by Zariski-locality of `SmoothOfRelativeDimension d`. `of_openCover_of_isOpenImmersion` and `sigma` treat covers by, and disjoint unions of, open subschemes of one member `Y`.
- For both classes, `affineCoverScheme` and `affineCoverPair`: with `X` quasi-compact, the finite affine cover `X' = ∐ Uᵢ` and its kernel pair `X' ×_X X'` stay in the class.
- `isReducedEquidimensional_of_isIntegral`: an integral scheme locally of finite type over a field of characteristic zero is a member; its smooth locus contains the generic point, is integral, hence preconnected, and so has one relative dimension.
- Two instances: `affineCoverPair X` is locally of finite type over `k` when `X` is, and quasi-compact over `k` when `X` is separated over `k` (it is then affine).

## Watch for

`IsReducedEquidimensional` is not closed under arbitrary disjoint unions (a point and a line); `sigma` for it requires all pieces to be open in one member.

## References

[Kol07, Proposition 37] and [Kol07, Notation 64].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/ClassClosure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
