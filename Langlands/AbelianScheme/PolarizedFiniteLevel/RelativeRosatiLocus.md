# The relative Rosati locus of an actual order action

Let an abelian scheme with a chosen dual and a map to that dual be given over a scheme.
An action of a ring with a finite integer basis and an additive operation on that ring
specify two maps into the dual for each basis element. The closed scheme
`relativeRosatiLocus` is the intersection of the relative equality loci of these maps.

`relativeRosatiLocus_nonempty_iff` classifies factorization through this closed scheme
on every test scheme over the base. The canonical dual base change comparison
intertwines ordinary pullback with dualization. It identifies the pulled-back equations
with the Rosati equations on the basis. The two sides of the Rosati equation are
integer-linear in the element of the order, so equality on the basis extends to the
entire order. This internal derivation generalizes the finite equations in
`HarrisIntegralRosatiClosedLocus` using `DualMapEquality.finiteLocus` and actual
dual base change.
