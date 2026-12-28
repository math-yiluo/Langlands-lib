# Change of frame on the rigidified Picard group

For a field-valued parameter, let $M$ be the group at the mark and
let $E$ be a `RigidifiedRepresentation` of the framed centralizer
torsors. Assume the coefficient group is smooth. The construction
identifies the action and arrows in the quotient description in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.5.7
(p. 63), on each scheme over the parameter field. It uses the given
representation and requires no unframed Picard scheme.

In `RigidifiedRepresentation`, `markingMap` sends a point $g$ of $M$
to the class of the trivial torsor with frame $g$. It is the morphism
`Framing.frameMap` of [the marking construction](MarkingMap.md). Naturality follows
from `framedUnit_restrict` and the homomorphism property follows from
`Framing.point_mul`. The scheme action `framingAction` is translation
by this homomorphism. `FramedTorsor.translateUnit` exhibits the unit
comparison for contracted products with the modified frame. The
balancing law moves $g$ from the first factor to the second. It follows
in `point_translate` that the action on the representing group is the
one induced by changing the frame.

Given framed torsors $P,Q$ over a test $T$, an arrow $e$ of their
underlying torsors defines `frameLabel P Q e` in $M(T)$. Its value
$g$ is characterized by $e(g\cdot p)=q$ for the two frames $p,q$.
Simple transitivity gives existence and uniqueness. Equivariance gives
label $1$ for the identity and label $g' g$ for the composite with an
arrow labelled $g'$. The equivalence `frameArrows` identifies all such
underlying arrows with

$$
\{g\in M(T)\mid g\cdot [P]=[Q]\}.
$$

Indeed, equality of the two framed classes supplies an isomorphism,
and thinness of the framed groupoid gives its uniqueness for fixed $g$.
This calculation concerns arrows between objects equipped with frames.
An arbitrary torsor can require a cover to acquire a frame.
