# Projection of the initial twisted point

The `FullTorus.Projection` used in `CommonLeviProjection` is determined by a condition on group automorphisms. This module derives the construction from the torsor description of a twisted space.

For a group map \(f:G\to H\) and origins \(x,y\) in two twisted spaces, `TwistedSpace.basedMap` sends \(a x\) to \(f(a)y\). Simple transitivity gives the left translation formula and uniqueness. The relation
\[
 f(\operatorname{ad}(x)a)=\operatorname{ad}(y)f(a)
\]
gives right equivariance by writing \(x a=\operatorname{ad}(x)(a)x\). Conversely `ad_map` recovers the relation at every point from the two equivariances by cancelling the left action.

In `CommonTwists.Refined.FullTorus` take \(x\) to be the exponential of the initial Lie vector times the twisted torsion point, and \(y\) the left translate of the pinned origin by the image of the torus coordinate. `Compatible` is the displayed relation for these two points under the geometric adjoint map of the Levi matching. `project` constructs the projection from this relation. `Projection.compatible` and `Projection.unique` prove necessity and uniqueness of the underlying function.

Finally `Projection.action` applies `ad_map` to the Levi coordinates and then to the projection. This identifies the action of the rational Levi automorphism in the coordinates in which the pinning is evaluated.
