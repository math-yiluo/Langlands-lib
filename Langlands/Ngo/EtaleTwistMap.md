# Maps between twists

`TwistMapStatement` gives the morphism part of twisting by an étale torsor,
as used for $χ$ and the section $ϵ$ in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS **111** (2010), §1.3.3, p. 11. The
statement concerns a fixed right torsor for a discrete group $D$, two
$X$-schemes $Y,Z$ with left $D$-actions, and twists of both in the sense of
`TwistedSpace`. For each equivariant $p:Y\to Z$ it asserts existence and
uniqueness of a morphism of twists given by $[s,y]\mapsto[s,p(y)]$ in every
frame. Neither scheme is required to be affine once the twists are given.

The chart condition `IsTwistOf` is proved to be stable under identity and
composition. Given a frame, `mapInFrame` computes the prospective map on a
point by undoing the source chart, composing with $p$ and applying the target
chart. Surjectivity of the source chart reduces its naturality to naturality
of both charts. Changing a frame by a constant element preserves this formula
by the two change-of-frame laws and equivariance.

The existence and uniqueness assertion is left open here. Given that
assertion, `TwistedSpace.comparison` constructs the canonical isomorphism
between two twists of a single action. It lifts the identity in both
directions and applies uniqueness to both composites. `comparison_apply`
computes this isomorphism in each frame.
