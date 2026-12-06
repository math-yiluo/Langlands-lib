# Regular coordinates on the stalks of a smooth scheme

Module `Hironaka.Scheme.IdealSheaf.Derivative.StalkCoords`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let X be smooth of relative dimension n over a characteristic-zero field k. The regular local stalk at x has `RegularCoords` whose derivations are k-linear (`exists_regularCoords_stalk`). The number of parameters is the dimension of the stalk, not necessarily n. In `exists_regularCoords_stalk_of_span_eq` one may prescribe a family of that length spanning the maximal ideal.

The construction chooses lifts of a transcendence basis of the residue field over k, separating because k has characteristic zero. The differentials of the regular parameters and of these lifts give a basis after tensoring with the residue field. Since the stalk is formally smooth (`formallySmooth_stalk`, as a localization of a standard smooth chart) and essentially of finite type over k, its module of differentials is finite projective, and that basis lifts to a basis of it. The dual coordinate functionals are the required derivations; they commute because their commutator vanishes on that basis, and the two families of dual derivations express an arbitrary k-derivation through its values on the parameters and on the transcendence lifts (`exists_regularCoords_stalk_aux`).

If the residue field is algebraic over k, the transcendence basis is empty. Theorem `exists_regularCoords_stalk_of_isAlgebraic` consequently supplies the stronger `SpansDerivations k` condition, with only the parameter derivations needed. At a point whose residue field is not algebraic over k the coordinate derivations do not span, since the dual of a transcendence lift kills every parameter; `exists_regularCoords_stalk` gives only k-linearity.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Derivative/StalkCoords.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
