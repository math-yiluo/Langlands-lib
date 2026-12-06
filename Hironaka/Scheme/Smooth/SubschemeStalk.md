# The stalk of a closed subscheme is the quotient of the stalk by the stalk ideal

Module `Hironaka.Scheme.Smooth.SubschemeStalk`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a closed subscheme V(Z), each point in the support of Z comes from a point z of that subscheme. The theorem `ker_stalkMap_subschemeι` computes the kernel of the local ring map at z as the stalk of Z at its image, using an affine neighborhood and the localization of the quotient. The map is surjective, so `stalkQuotientEquiv` identifies the quotient by this ideal with the subscheme stalk, compatibly with taking classes.

The induced equivalence `residueFieldStalkEquiv` identifies the ambient and subscheme residue fields and commutes with the residue maps. Also, a point of the closed subscheme over a closed point is closed, since the closed immersion is injective on points and the singleton is the inverse image of a closed singleton.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/SubschemeStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
