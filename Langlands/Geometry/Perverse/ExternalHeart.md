# Arrows under the external square

`ExternalHeart k ℓ` says that the derived external product of two middle
perverse sheaves on a separated finite type scheme over the finite field
`k` lies in the middle heart on its square. This is the geometric hypothesis
in `square_arrow`. It is the heart-preservation part of the external
product argument for amplifying a weight estimate.

Assume `ExternalHeart`. For a map $f:A\to B$, factor the map on squares as

$$
A\boxtimes A \longrightarrow B\boxtimes A \longrightarrow B\boxtimes B .
$$

With one argument fixed, the derived functor is a pullback followed by
tensor product with a fixed object. Both functors are triangulated. The
hypothesis lets us restrict their composite to the hearts. To check
exactness there, complete a short exact sequence to a distinguished
triangle, apply the composite, and use the heart criterion for a short
exact sequence again. Apply this to a monomorphism and its cokernel or to
an epimorphism and its kernel. Both arrows in the display then preserve
the relevant property, and so does their composite.

This proves the arrow assertion used in `Doubling`. The weight assertions
require separate comparisons on the external square.
