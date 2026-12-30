# Class labels of translated relevant points

In Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1, pp. 119–120 and I.5.4, pp. 129–130, the geometric dual
decomposes over semisimple classes. This module uses the support
description of that local dual to relate two actions used in the
translation argument of II.4.6–8. One action is on regular indices and
the other on the points carrying orbital integrals.

Let $x$ be relevant, so that the twisting character is trivial on its
stabilizer. Suppose an orbital measure at $x$ descends to the test
quotient and represents a distribution in the local dual at $c$.
The point $x$ belongs to the support of the distribution on raw tests by
`support_represents`. By `fiberSupport`, this support lies over the
singleton $\{c\}$, whose preimage is closed. Thus `label_of_local` gives
$\pi(x)=c$. Here and below, the class space is Hausdorff, locally compact
and totally disconnected.

For a motion indexed by a topological space with a group structure, assume
the group elements acting on its test chart come from a homomorphism.
`inverse_onDist` composes the pullbacks for $t$ and $t^{-1}$ and uses
injectivity of the test chart. On the dual their composition is the
identity. Apply `onDist_local` twice to a measured orbital distribution.
The preceding support argument now gives
`inverse_label` on classes represented by relevant points.

`point_label` starts with a `PointShift` for a translation having the
same raw test map as the motion at $t$. Equivariance preserves relevance.
The pushed orbital measure represents the translated distribution,
which belongs to the local dual at the moved label. This identifies the
class of the translated point.

Finally, `Motion.hasValues` takes one chosen orbital value on each
relevant rational orbit of the original fiber. Assume their translates
belong to a set $U$. Cover the original fiber with values in the preimage
of $U$ by `hasValues_of_representatives`. For a relevant point of the
moved fiber, pull back the point by the shift homeomorphism. It remains
relevant, and `point_label` followed by `inverse_label` places it in the
original fiber. Push the resulting measure forward and use uniqueness
of the represented distribution to get a value in $U$. This proof needs
no compatibility of the two class actions at irrelevant points.
