# Picard action on isomorphism classes of framed loop products

This is a deduction from the arrow description of a loop product in
`LoopOrbitCoordinates`. It concerns the framing used to remove global
automorphisms before counting Picard twists. All assertions about a
geometric product are conditional on the specified frame data.

Let $F$ be the functor of frames on a groupoid $T$ with local factor
$X$, global factor $B$ and loop labels $Z$. The category of elements of
$F$ consists of objects with one frame and arrows preserving that frame.
Write $U$ for the possible framed global factors and $Q$ for their
commutative group of classes. A `Marking` supplies a surjection $U\to Q$,
frames on the product covering every choice of frame up to isomorphism,
and a map $g:Z\to Q$. For one specific label $z$ translating $x$ to $y$,
it requires that a comparison preserving the two frames exist precisely
when the global classes satisfy $q=r g(z)$.

`Marking.same` uses the original bijection on arrows and this test to
describe all isomorphisms up to existence. Thus `pair_eq_iff` identifies
two framed classes $[x,q]$ and $[y,r]$ precisely when some $z$ translates
$x$ to $y$ and $q=r g(z)$. If the category of elements is thin, two
loops acting alike at a single local point and with equal images under
$g$ give arrows between the same two framed objects. Thinness equates the
arrows, and injectivity of the bijection recovers equality of labels.

Assume that translation comes from a group action. If a single point
$x$ has trivial stabilizer, compare $[x,g(z)g(w)]$, $[wx,g(z)]$ and
$[zwx,1]$. Transitivity gives a loop translating $x$ to $zwx$, which must
be $zw$. This proves `glue_mul`. The subsequent construction needs only
multiplicativity, so it also applies if that property is known independently.

Every framed class has a product representative by transport of a frame
along an isomorphism in the unframed cover. The class equality test makes
$[x,q]\mapsto [x,aq]$ independent of representatives and gives an action
of $Q$. For the neutral slice $x\mapsto[x,1]$, the same equality test gives
equivariance and existence of transporter lifts. Uniqueness above proves
`Marking.presentation` under thinness. Finally, compatible bijections of
$X,Z,Q$, multiplicative on the groups, preserve the equality test in both
directions. They give `frobenius` on classes, acting in product coordinates
and intertwining the action by `frobenius_smul`.
