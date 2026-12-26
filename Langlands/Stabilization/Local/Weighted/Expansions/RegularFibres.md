# Choosing Levi transfers over a regular support parameter

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.9, printed pp. 341–343, the reduction to individual transfers
at the start of the proof is used on p. 342 with control of the support
of the stable input. `RegularFibresStatement` isolates the support argument
for a common parameter. The geometric surjectivity of the family of Levi
transfers is already part of `LeviTransfers.image`.

`RegularFibres` supplies a zero-dimensional Hausdorff parameter space,
an invariant source parameter and a stable parameter for each target.
The latter is read on the base of the auxiliary extension. On the norm
locus of every matching row their values must agree. All target fibres
over values attained at ambient strongly regular Levi points must be
finite unions of rational orbits downstairs. The parameter may for
example encode the image of a semisimple class. The implication leaves
the construction of these maps, orbit finiteness and `DescentLaws` as
inputs.

The joint test transfer is injective and each transfer commutes with
clopen cutoffs. If a distribution on the source invariant quotient is
supported over one such value, it is a sum of transposed transfers of
stable geometric distributions supported over that same value. Here
support is tested on compact or auxiliary representatives vanishing on
the fibre. No choice of density on the parameter space is involved.
All transfer factors and Haar coordinates are those of the supplied
matching rows.

Finally `regularGeom` is contained in the span of the individual images
with this support property. `good` records the permissible stable inputs
for the spanning condition in `RegularRestriction`. An application to the
smaller stable integrals still needs regularity in their ambient groups
for these inputs.
