# Functoriality of `BD_{n,m,j}` under smooth morphisms

Module `Hironaka.Resolution.Algebraic.BoundaryClearing.FunctorialityPullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For two triples related by smooth pullback over the same field, `Hironaka.BD.Zminus1_pullback` identifies the first centre with the pullback of the selected union of boundary components. Flatness preserves images of generic points and lifts generizations; smooth pullback preserves the relevant orders. These two directions give equality of supports, and stalkwise the ideals are either the corresponding boundary ideals or unit ideals. `restrictionMap` is the induced map between the selected boundary subschemes in the cartesian square, smooth when the ambient map is smooth and surjective when it is surjective.

Over a characteristic-zero field, with D-balanced ideals of exact maximum order m on both triples, `isPullbackOf_restrictedTriple` shows that the marked triples on the blown-up hypersurfaces form a pull-back pair along the induced morphism `restrictedMap`, which is smooth, and surjective when the ambient map is. The restricted exceptional divisor ideal is the unit ideal, giving the divisibility needed in the flat marked-transform comparison. The total transforms of the remaining boundary compare by flat pullback. `domain_pullback_of_surjective` proves preservation of the standing domain for a smooth surjection when the source also satisfies the dimension bound.

For lower-dimensional assignments B defined at mark m, `functor_commutesWithSmoothSurjections` gives literal equality with the pulled-back output when B commutes with smooth surjections. `functor_commutesWithSmooth` assumes the full smooth comparison for B and allows deletion of newly empty centres on general smooth pullbacks, comparing objects that both lie in the standing domain. The raw comparison first exchanges pushforward with pullback, and then transports the first centre and the lower-dimensional sequence. See [Kol07, 34.1] and [Kol07, Lemma 102].

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/BoundaryClearing/FunctorialityPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
