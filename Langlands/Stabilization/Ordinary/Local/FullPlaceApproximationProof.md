# Projecting principal norms to the completion

`fullPlaceApproximation` proves `FullPlaceApproximationStatement`. The
image of $E^\times$ is dense in $E_w^\times$. Indeed the inclusion of
units into the completed field is open, so every nonempty open set of
units has image containing an element of $E$, necessarily nonzero.

For a pure tensor with first factor in $E^\times$, compose principal
inclusion with projection to $w$, tensoring both maps with the identity
on $D$. The resulting map evaluates the first factor in the completion
and takes it back to $M$ by the chosen isomorphism. By `Rep.norm_comm`
the map commutes with the norm. This computes the local point obtained
from the global norm.

Take the closure of the subgroup of projected global norms. Its inverse
image under each continuous cocharacter norm map is closed and contains
the dense set just found. Thus every local pure tensor norm lies in this
closure. The isomorphism on units covers every first factor in $M$,
and tensor induction and closure under addition give the general case.
