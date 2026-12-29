# Embeddings of the branch field as points of the cover

Let $K=k((t))$, let $F/K$ be the finite branch field and let $A$ be the
integral closure of $k[[t]]$ in $F$. For an extension $\Omega/K$, each
$K$-embedding $\alpha$ of $F$ into $\Omega$ gives a morphism `toBranch α`
from $\operatorname{Spec}\Omega$ to $\operatorname{Spec} A$ above the Laurent
point. `Branch.exists_lift` recovers such an embedding from any morphism over
this point by [`Branch.generic_square`](RotatingBranchSeparable.md) and the
affine scheme description of algebra maps.

Compose with the inclusion $i$ into the pullback of the cover to the disc
and project to $Z$ to obtain `point i α`. These points have the same map
to the base by `Branch.point_comp`. Equality of two of them implies equality
in the pullback, since their maps to the disc also agree. Cancel the
monomorphism $i$ and use the generic fibre pullback again to recover equality
of the embeddings. This proves `Branch.point_injective`.

For a clopen branch with $A$ local and closed centre $y$ in $Z$,
`Branch.fixed_iff` characterizes automorphisms of the cover fixing $y$.
Given a fixed embedding, its translated point comes from an embedding if
and only if the automorphism fixes $y$. In one direction
[`Branch.range_of_fix`](RotatingBranchCentre.md) lets the translated map
lift through the open immersion. In the other, equality of the translated
point with a point from an embedding gives an intersection in the pullback,
so `Branch.fix_of_meet` applies.
