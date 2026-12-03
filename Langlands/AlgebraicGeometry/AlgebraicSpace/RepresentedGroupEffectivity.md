# Recovering a group algebraic space from a solution of its descent datum

`RepresentedGroupDescent.representableBy_of_solution` starts with a
separated algebraic space carrying a presheaf of groups. Over an fpqc
base change, a representing scheme determines the group-scheme datum
of `RepresentedGroupDescentData`. A solution of that datum represents
the original space.

The proof sends the base-changed atlas to the representing group scheme.
Given two morphisms into this atlas over the same original atlas point,
the presheaf point comparison identifies their images after transport
through the overlap isomorphism. This gives membership in
`SchemeSolution.sectionSubgroup`, so `SchemeSolution.fpqcSectionDesc`
descends the map on the atlas to the solution scheme and computes its
pullback. `representableBy_of_descendedAtlas` identifies the original
space with the descended scheme by comparing the two atlas
presentations.

The construction uses the Čech compatibility of `GroupScheme.Descent.Data`
and the actual represented atlas criterion of `FpqcRepresentedAtlasDescent`.
