# The torsor action on the patched scheme

Let $A$ be a patch of torsors for an affine group scheme $G$ over $S$.
Given `AffineObjects i j`, `model_nonempty` constructs a flat affine $X$
with a `Model X A`. The local torsors are affine by `FppfTorsor.affine`.
Their common restriction is taken on the first side, and the transition
identifies it with the second restriction. The resulting Cartesian squares
are exactly the two input squares for `AffineObjects`.

Now suppose $G$ is also flat and `AffineArrows i j` holds.
`Chart.operation` evaluates the local action on the two coordinates of a
point of $G\times_S X$. `Model.act_eq` gives compatibility, so
`LocalMap.glue` supplies a morphism $m:G\times_S X\to X$.
`Model.action_nonempty` checks the unit identity as a map on $X$ and the
multiplication identity as maps on $G\times_S(G\times_S X)$. Both domains
are flat affine. Hence `AffineArrows.ext` reduces the identities to the
local laws. Applying them to arbitrary points supplies the two premises of
`schemeActionOfPointLaws` and yields a `Model.Action`.

The shear sends $(g,x)$ to $(gx,x)$. On each test over a piece its inverse
problem is solved uniquely by `Chart.simple` because the second coordinate
is prescribed and the first determines the unique group element.
`Model.Action.shear` applies `AffineArrows.isIso` to glue the inverse.

For `IsCartierPatch`, `Model.surjective` lifts each point of the base to
one of the pieces, using the isomorphism over the divisor for points in its
support and the open complement elsewhere. The corresponding torsor is
surjective, so its points supply lifts to $X$. Thus $X\to S$ is a faithfully
flat quasi-compact morphism. If $G\to S$ is locally of finite presentation,
`lfp_of_shear` descends local finite presentation of $X\to S$ along itself.
Indeed the second projection of $X\times_S X$ identifies via the shear with
the second projection of $G\times_S X$, a base change of $G\to S$.
