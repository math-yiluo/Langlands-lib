# Removing the covering exponential in the original Levi

The shifted representatives of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.4, have a common central summand. This module proves
integrality of the residual rational factor at the initial point of a
geometrically positioned exponential row.

`upper_bound` passes the bound on the connected centralizer to its simply
connected derived cover, then restricts it to the closed covering Levi.
The embedding of the pinned group in the cover is a monomorphism by the
covering identification. There is no additional bound on the field in
this step. The Galois-fixed point from the exponential splitting gives a
rational point by descent. Inverting it and applying the geometric
exponential criterion gives `negative`, the exponential of the negative
covering vector.

`residual` multiplies the initial point by the image of this rational
exponential in the original Levi. For `residual_mem`, the initial
exponential pair supplies a logarithm inside the connected centralizer.
Map the negative vector along the lower covering map and the Levi
inclusion. The two vectors in the connected centralizer sum to the
prescribed translation. Its centrality and the cover reduction imply
that its full scheme centralizer is the entire group. The theorem
`CentralResidual.integral` puts the product in the integral model of
the connected centralizer. The inclusion square and the two hyperspecial
intersection formulas put `residual` in the integral model of the
original Levi.
