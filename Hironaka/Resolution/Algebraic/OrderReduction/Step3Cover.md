# Pulling a local cover back along a smooth morphism

Module `Hironaka.Resolution.Algebraic.OrderReduction.Step3Cover`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Over a field of characteristic zero, let `g : TU ⟶ T` be a local cover (a surjective coproduct of open immersions from a triple of `localClass n m`, with `T` and `TU` in `BOClass n m`), and let `h : T′ ⟶ T` be smooth with `T′.IsPullbackOf T h` and `T′` in `BOClass n m`. `exists_localCover_pullback` gives a triple W on the fibre product `TU ×_T T′` with projections `h′ : W ⟶ TU` and `g′ : W ⟶ T′` forming a pull-back square, such that W is the pull-back of TU along `h′` and `g′` is a local cover of T′. The projection `h′` is smooth, and surjective if h is.

The common scheme has the required separated, quasi-compact smooth structure over the field. Its ideals and boundaries agree by composition of inverse images in the fibre square. Pulling back the smooth maximal-contact hypersurface from TU shows W is in `localClass n m`.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/OrderReduction/Step3Cover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
