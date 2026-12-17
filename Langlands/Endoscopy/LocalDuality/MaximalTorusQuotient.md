# Maximal torus presentation of the algebraic fundamental group

The inclusion of the dual centre into the dual torus in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §1.6.4, p. 16,
corresponds on integral character groups to quotienting by the coroots.
This module states the identification of that quotient for the map used
by `fixedCentreRestriction`.

Let K be a separable closure of a field F, and let i be the inclusion
of a maximal torus T in a connected reductive F-group G.
`IsGeometricDatum` means that the root datum P on the character and
cocharacter lattices of the base change of T is a root datum of the
base change of i, in the sense of `GroupScheme.IsRootDatumOf`.

`MaximalTorusQuotientStatement` assumes `TorusFundamentalStatement` and
states that `torusFundamentalMap` for i is surjective and has kernel
exactly the integral coroot span of each such P. In particular the
quotient retains its torsion, which can contribute to the components
of the dual centre.

The mathematical reason for the identification is the presentation by
the preimage of T in the simply connected cover of the derived group.
`TorusFundamentalStatement` relates the map for i to projection in that
presentation followed by change of choice. Over K the cocharacter image
of the simply connected cover in the derived torus is the integral
coroot span by `IsCentralIsogeny.range_cocharacterMapInt_eq_corootSpan`.
The derived subgroup has the same coroots in T. The comparison in
`AlgebraicFundamentalGroup.Choice.corootSpan_le_corootImage` gives one
inclusion, and identifying the preimage torus with the split maximal
torus of the cover gives the reverse inclusion. This is a geometric
statement over a separable closure and has no local field hypothesis.
