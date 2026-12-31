# Support of a move between two positions

This module relates `Move.Tight` from `FacetMoveMatrix` to the reductions in
`FacetNonTameReduction`. Both ends use the same chart, with separate shifts.
The toral block counts as exact when at least one of its coordinates attains
the valuation bound. Testing a basis of the character lattice suffices, since
evaluation at any character is an integral combination of those evaluations.

`Move.source` expands a vector in the coordinate axes. If an output coordinate
attains its bound, at least one summand attains it. Both the input coordinate
and the matrix coefficient of that summand must attain their bounds. Applying
this twice to a root axis sent forward and back gives `Move.contact`, a block
with tight entries in both directions.

`Move.exists_action` uses `Move.integral` from `FacetMoveSection` to shift a
move to an integral section and then uses adjoint compatibility of reduction.
A lifted toral vector can contribute only through an exact toral input. The
prime-to-characteristic grid therefore puts its residue image in blocks with
tame target shifts. For a root axis the scaling factor is the root value of the
source shift, so its reduction is the unit root vector. Every tight entry from
that axis gives an active block of the image by the exactness criterion for
reduced vectors.
