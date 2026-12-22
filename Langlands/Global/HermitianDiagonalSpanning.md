# Rational spanning sets in a fixed adelic compact set

Consider an anisotropic diagonal form on $D^I$ with symmetric unit
coefficients, where $D$ is a finite dimensional simple rational algebra
with involution. `exists_compact_diagonal_span` gives a fixed compact set
in the adelic vector space such that for each adelic isometry $g$ the
rational vectors carried into that set span $D^I$ over the rationals.

`movedPlaneLattice` consists of the nonzero rational lattice vectors after
extending $g$ by the identity on the two coordinates of a hyperbolic plane.
This extension is given by `adelicPlaneNullSection`. The right action uses
its inverse to evaluate $g$ itself. `measurePreserving_adelicPlaneAction`
and `planeHaar_planeDomain` therefore permit Blichfeldt's theorem to be
applied to the inverse image of any compact set of measure greater than one.
The resulting difference belongs to `movedPlaneLattice`.

For packing, first project to the diagonal summand, where
`exists_diagonal_packing` forces the rational component of a small
difference to vanish. The fixed plane coordinates are controlled by
`discrete_planeVectorLattice`. This supplies the common neighborhood needed
for `exists_compact_spanning_differences`, with projection to the real
diagonal summand. Project its compact set to both adelic factors of that
summand. If the resulting rational vectors failed to span, a nonzero
rational linear functional killing them would extend to a real linear map
killing the entire real span after composition with the inverse isometry.
Evaluating on pure tensors contradicts injectivity of scalar extension.
