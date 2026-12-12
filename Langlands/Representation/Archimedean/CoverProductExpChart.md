# Products of lifted exponentials

The function `RealReductiveGroup.coverProductChart` multiplies an ordered
list of exponentials lifted to a finite central cover. Projection is the
product `RealReductiveGroup.productChart` in the base group. The module
extends the single-coordinate translation formula for `productChart` to the
cover.

For a fixed coordinate, the two expressions in the translation formula
are continuous lifts of the same real curve. They agree when the coordinate
has its original value, so uniqueness of lifts identifies them along the
whole real line. The adjoint direction in the formula uses the tail in the
base group. This allows partial derivatives in lifted product coordinates
to use the same coefficient functions as in the base group.
