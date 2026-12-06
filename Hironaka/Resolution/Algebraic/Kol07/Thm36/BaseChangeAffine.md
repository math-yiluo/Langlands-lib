# Base change of the resolution functor

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.BaseChangeAffine`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a field map k → L between characteristic-zero fields, `admissibleEmbedding_baseChange` lifts an admissible embedding through a base-change square. `BRAffine_baseChange_of_class` proves exact pullback compatibility for affine X and its base change, both in the reduced equidimensional class. The ambient principalization commutes with field extension (`BP_baseChange`), and `BRAffine_eq_pullback_of_BP_eq_pullback` concludes: for admissible pairs of X over k and Z over L whose runs satisfy `BP TZ = g^* BP TX` along a flat g of ambients, and a flat surjective f : Z → X compatible with the embeddings, `BRAffine L Z = f^* BRAffine k X`. Its proof transports the first containing index through a component and its generic point, compares the restricted prefixes, and uses that deleting empty centers commutes with pullback along the flat surjection f.

`BR_baseChange_of_class` gives the corresponding equality for separated, quasi-compact, locally finite type members of the class. The coproduct of the inverse images of the finite affine cover of X is a base change of the original cover coproduct. The affine result compares sequences there; affine-cover descent and injectivity of pullback along the new cover give equality on the base-changed scheme. Membership in the class is assumed on both sides of the base-change square.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/BaseChangeAffine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
