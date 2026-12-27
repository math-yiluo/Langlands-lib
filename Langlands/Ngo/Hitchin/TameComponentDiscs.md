# The marked comparison on the curve and its completed discs

`TameComponentDiscsStatement` gives the comparison used in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§4.8–4.9.1
(printed pp. 67–69), in the form needed by `MarkedComponentPicardRankStatement`.
The formulation with adapted frames, neutral norms and specified discs
is a derived description of the geometric input.

Take a smooth proper geometrically connected curve over a field in good
characteristic for the given reduced root datum. The outer twisting group
is finite. A finite étale scheme represents the twisting torsor. Start with
a commutative group with dilation on the toral base and a regular cameral
evaluation satisfying `IsRoot`. Assume its line twist is smooth and affine.
Over an algebraically closed extension take a parameter whose regular open
is nonempty. For each choice of adapted line frames the resulting evaluation
extends the regular torus chart.

Fix a marked component of the normalization of the split cameral cover,
with the mark above the regular locus. Its projection has the curve
properties in `ComponentDeck.CurveProperties` and admits a smooth affine
unit restriction. For every finite basis of the cocharacter lattice the
construction takes powers of this restriction, then the fixed group for
the component stabilizer. Write \(J\) for the pullback of the twisted
group and \(H\) for this fixed group. The map \(j:J\to H\) is the
one obtained by restricting the evaluation to the component. It induces
the prescribed chart map, and is an isomorphism over the regular open.

Both groups are smooth affine. The induced action has a `NeutralNorm`,
including smooth quotient presentations of the neutral fixed group and
of the neutral part of the norm kernel. The condition `CameralPicardDiscs`
provides, at each geometric point of the curve outside the regular open,
a formal disc centred there and an arc in local coordinates for the
parameter. The pullback of \(j\) on **that same disc** satisfies
`IsCameralDiscMap` for the arc. This supplies the local comparison before
any assertion about the product of the local Picard kernels.

The order of the component stabilizer need not be a unit. Only the
stabilizers of geometric points enter the inertia bound. For the separate
conclusion `FiniteEtaleSections` of \(H\), the fixed torus over the
geometric field is required to be finite and formally unramified.
