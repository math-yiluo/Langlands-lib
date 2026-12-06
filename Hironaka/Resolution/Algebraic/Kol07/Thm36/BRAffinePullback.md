# The affine resolution along a smooth pullback of admissible pairs

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.BRAffinePullback`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`BRAffine_eq_eraseEmpty_pullback_of_admissible` compares affine sequences of reduced equidimensional schemes X and Z, locally of finite type and quasi-compact over a characteristic-zero field. It requires admissible embeddings into ambient triples, a smooth morphism of their ambients giving pullback triple data, and a flat map f : Z → X making the embeddings commute. Then `BRAffine k Z` is the pullback of `BRAffine k X` after erasing empty centers.

On nonempty Z the proof chooses an irreducible component and a component of X containing its image. Flatness identifies their generic points under f. The index of the first containing center is compared through the two component ideals and then through the index shift from erasing empty centers; the resulting ambient prefixes give the same restricted sequence. If Z is empty, both erased sequences are empty.

The file also shows that for a Noetherian X in the class `HasDisjointIntegralComponents` every irreducible component is integral, both as the open subscheme `irreducibleComponentOpen` (`isIntegral_irreducibleComponentOpen`) and as the closed subscheme of `irreducibleComponentIdeal` (`isIntegral_irreducibleComponent`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/BRAffinePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
