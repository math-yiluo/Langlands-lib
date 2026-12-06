# The étale neighbourhood pair of the graph at the diagonal point `(p, p)`

Module `Hironaka.Scheme.Smooth.GraphDiagonalPair`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Suppose both lists of étale coordinates on U vanish in the residue field of p. The map from Spec κ(p) to their graph gives `graphDiagonalPoint` over p under both projections. The projection maps induce residue-field isomorphisms there, since each composite from Spec κ(p) is the canonical point map and is surjective on stalks. The definition `graphNbhdPair` packages this point and the two étale projections with their pulled-back coordinate identities.

Composing the projections with U → X gives `graphEtaleNbhdPair`, whose two maps have the same structure map to Spec k. Their compositions with the chosen residue-field point coincide. Thus `graphEtaleNbhdPair_stalkHom_sub_mem` puts the difference of the two images of any stalk element in the maximal ideal, while `graphEtaleNbhdPair_stalkHom_germ` gives exact equality for the corresponding coordinate germs. The existence theorem `exists_etaleNbhdPair_of_etaleCoordinates` packages these conclusions.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/GraphDiagonalPair.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
