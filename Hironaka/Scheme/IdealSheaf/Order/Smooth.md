# Invariance of the order under smooth morphisms

Module `Hironaka.Scheme.IdealSheaf.Order.Smooth`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a smooth scheme morphism f : Y → X, `ord_map_stalkMap_of_smooth` gives equality of the order of any ideal in the local ring at f(y) and of its extension to the local ring at y. On affine neighborhoods the stalk map is isomorphic to a localization of a smooth ring map. The local order-faithfulness theorem reflects containment in powers of maximal ideals, and `OrdFaithful.of_arrow_iso` transports this across the isomorphism of local ring maps.

The formula for stalks of inverse image ideals then gives `ord_comap_of_smooth`, and `ord_comap_of_etale` specializes it to étale maps. No smoothness over a field or characteristic assumption on either scheme is needed.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/IdealSheaf/Order/Smooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
