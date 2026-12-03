# Coordinates on the nonnegative Moy–Prasad Lie grades

The integral Lie quotient in KP §13.3.4 can be computed by reduction of the
tangent space of the depth model. `IntegralModel.lieCoordinateReduction` is
the model's Lie reduction followed by coordinates on the special-fibre Lie
algebra. Smoothness makes it surjective with kernel the maximal ideal times
the integral Lie module. For an inclusion of depth models, naturality
identifies the reduction of the range of its differential with the range of
the special-fibre tangent matrix.

`IntegralModel.lieQuotientCoordinates` applies this calculation to a family
of model maps extending the generic identity. The sum of the ranges of their
integral differentials maps into the generic Lie algebra as the sum of their
Lie lattices. If this sum contains the maximal-ideal multiple of the
non-strict lattice, its inverse image from the generic Lie algebra contains
the reduction kernel. Projection modulo the sum of the special-fibre tangent
images therefore has exactly the strict lattice as its kernel on the
non-strict lattice. The first isomorphism theorem gives coordinates on the
integral grade and computes them on a tangent representative by reduction
followed by the projection.

At a nonnegative depth, `moyPrasadLieFiltrationEquiv` uses the Lie span
theorem to identify the integral tangent module with the non-strict
filtration lattice. The strict lattice is the sum of the Lie lattices at
strictly greater depths. Periodicity puts the maximal-ideal multiple of
the non-strict lattice inside the lattice one step deeper.
`moyPrasadGradedLieCoordinates` specializes the quotient calculation to
these lattices and promotes the equivalence to the residue field using the
surjectivity of the residue map.

The construction follows Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
§13.3.4, pp. 470–471. The kernel calculation implements the passage from
the integral Lie lattices to the special-fibre tangent quotient in that
construction.
