# Deleting empty blow-ups commutes with pull-back and push-forward

Module `Hironaka.Scheme.BlowUpSequence.EraseEmptyTransport`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`eraseEmpty_pullback_of_flat_surjective` commutes erasure with raw pullback along a flat surjection. Such a map detects the unit ideal, and its induced blowup map stays flat and surjective, so the same first-center case recurs on both sides. In the unit-first case the relation `inv_blowUpπ_comp_blowUpMap` matches the two transports through the projection isomorphisms. For arbitrary pullback, `eraseEmpty_pullback_eraseEmpty'` gives equality after erasing upstairs even if erasure was done downstairs first; a nonempty center can become empty upstairs. `eraseEmpty_pushforward` commutes erasure with pushforward along a closed immersion, since a pushed-forward center is unit exactly when the original one is. `eraseEmpty_cons_eraseEmpty` allows erasing the tail before the whole sequence.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/BlowUpSequence/EraseEmptyTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
