# The strict transform at the first containing centre is a component of the centre

Module `Hironaka.Resolution.Algebraic.Kol07.Thm36.Identification`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

`isOpenImmersion_inclusion_of_isGenericPoint` considers closed subschemes V(T) ⊆ V(Z) of a Noetherian space underlying a scheme, with V(Z) regular. If the generic point of V(T) is also a generic point of V(Z), the inclusion is an open immersion. The range is its irreducible component in V(Z). Components of a Noetherian regular scheme are disjoint because its local rings are domains, hence each component is open. A closed immersion into the reduced target with this open range is an open immersion.

`isOpenImmersion_inclusion_of_firstCenterIndex` applies the criterion to the strict transform of an integral V(I) in a Noetherian ambient scheme. At the first containing center, whose subscheme is assumed regular and whose image lies in V(I), the strict-transform generic point is unique over the original generic point. Any generalization in the center has the same image by maximality there, and must therefore equal that point. Thus the strict transform is open in the center; `smooth_subschemeι_comp_of_isOpenImmersion_inclusion` transfers smoothness from such a center.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Kol07/Thm36/Identification.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
