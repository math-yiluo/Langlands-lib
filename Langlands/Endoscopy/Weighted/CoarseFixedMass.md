# Counting fixed isomorphism classes

For a groupoid $C$, `CoarseClasses C M` records a surjection $p$ onto a set $M$
whose fibres are the isomorphism classes, together with finiteness of the
automorphism groups. This isolates the geometric point data used when passing
from a stack to a coarse space in a fixed point count.

Suppose an endofunctor $F$ induces $\tau$ on $M$ and $M^\tau$ is finite.
`CoarseClasses.fixedMass` proves finiteness of the groupoid of pairs
$(x,Fx\simeq x)$ and computes its complex cardinality, weighting each
isomorphism class of pairs by the reciprocal of its automorphism order.
The result is $|M^\tau|$. Neither finiteness of $M$ nor invertibility of
$\tau$ is required.

The proof is a specialization of `fixedGroupoidMass`. The projection to the
discrete category of $M$ is full because points detect isomorphisms. It is
essentially surjective, and its inertia kernels are finite. Compatibility on
objects supplies the natural isomorphism required for the fixed groupoid
comparison. On the discrete side, each fixed point gives a representative
with its unique structure arrow. These cover all objects, and the total set
of arrows from each representative to the family of representatives is a
singleton. The groupoid presentation formula therefore gives one unit per
fixed point. Pulling back the constant weight one gives the asserted mass.
