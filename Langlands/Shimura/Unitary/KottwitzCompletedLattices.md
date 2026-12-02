# Basis lattices in the completed tensor decomposition

`eventually_all_placesAbove` sends the finite set of exceptional places of a number
field to a finite set of rational places by contraction. Outside that image every place
above a rational place satisfies the original condition.

`integralCoordinates_iff_places` compares the rational basis formed from the integral
basis of the center and a basis of the algebra over the center with the latter basis
completed at each place. The coordinate formula `completed_coordinate` is proved on
pure tensors and extended by additivity. For a fixed algebra-basis index it identifies
the tuple of local coordinates with the image of the corresponding block of rational
coordinates under `integralTensorComparison`.

The published integral local tensor comparison identifies the product of the completed
integer rings with the image of the tensor of the integer lattice with the rational
completed integer ring. Expanding that tensor in the integral basis shows that its
image has integral rational coordinates. Conversely, integral rational coordinates
supply an integral tensor. This gives the lattice comparison used in the integral
model step of the good-primes proof for Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), pp. 655–656.
