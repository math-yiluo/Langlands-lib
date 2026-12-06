# The empty run of Step 3: below the mark, Step 3 does nothing

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.RealizeNil`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`step3_eq_of_star` shows that if a monomial state satisfies `Star s` for every s, then its run leaves the state unchanged and emits no centers. Every phase starts with an empty choice, so the claim follows by induction through the phases (`phases_eq_of_star`). `realize_eq_nil`: for a valid piece family whose state satisfies `Star s` for every s, `Φ.realize n m hV` is the empty blow-up sequence; the structure morphism f is an argument that the proof does not use.

Over a characteristic-zero field, for a quasi-compact smooth scheme with a valid piece family realizing an SNC boundary, `star_toState_of_maxOrd_lt` gives all these conditions if the associated monomial has maximum order below the mark. Each nerve face is contained in the face of some point of its intersection, whose exponent sum equals the monomial order there.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/RealizeNil.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
