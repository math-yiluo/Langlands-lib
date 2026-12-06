# The graph of two coordinate systems: the point `(p, p)`

Module `Hironaka.Scheme.Smooth.GraphPoint`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

For a scheme morphism surjective on stalks, `residueFieldMap_surjective_of_surjectiveOnStalks` makes the residue-field map surjective by lifting a representative of a residue class. In `isIso_residueFieldMap_of_comp`, surjectivity on stalks for a composite forces surjectivity of both residue-field factors by injectivity of field homomorphisms, so the second scheme map induces an isomorphism on residue fields at the specified image point.

For p in U, `specResidueFieldToOpens` is the canonical morphism Spec κ(p) → U, factoring through the spectrum of the stalk. If two lists of sections vanish at p, their affine-space maps agree on this morphism because the coordinate evaluations are zero and the scalar maps agree. Theorem `exists_graph_point` lifts this common pair to the graph of two étale coordinate systems and gives a point projecting to p with both residue-field maps isomorphisms.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/Smooth/GraphPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
