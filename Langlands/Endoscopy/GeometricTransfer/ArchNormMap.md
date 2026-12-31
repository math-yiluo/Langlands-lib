# Continuous norm on complex semisimple parameters

This construction concerns the geometric correspondence underlying
Mœglin–Waldspurger, vol. 1, I.5.7, p. 134. The input
`N : SimultaneousTransfer.NormData α θ` includes a geometric norm chart,
Weyl compatibility and descent of the nonzero twist determinant. In
particular `N.weyl` lifts each target torus normalizer action through
$\xi$ to a source conjugation fixing the origin $e$ under the twisted
action. This is the compatibility from the Weyl group inclusion of
I.1.8, p. 12. We use finite twisted trace coordinates on both sides
and an embedding of the algebraic closure into $\mathbb C$ continuous
on the `RCLike` base field.

For a matrix representation $\sigma$ of the geometric target group that is a
closed embedding, `targetPoint` records the twisted traces of $y$ and the
characteristic coefficients of $\sigma(y(e')^{-1})$ and its inverse. Here
$e'$ is the geometric central origin in the chart. Translation by its inverse
turns twisted conjugation into ordinary conjugation, so all these coordinates
are invariant. `targetValue` is the restriction to rational points.

For `normMap` and `norm_related` assume that the target twist $\theta$
has finite geometric outer order and that $\sigma$ is a closed embedding.
On the translate of the target torus by $e'$, the characteristic coordinates
alone give a proper map by `TwistedTrace.Embedding.proper_torus`. Adjoining
the continuous twisted traces preserves properness by the projection onto
these coordinates. The source tuple at $te$ is continuous in $t$.
Finite outer order gives closed target orbits on this translate, so
equal target trace tuples give a single geometric target class.
Weyl compatibility then gives a unique geometric source class for
such a class in the correspondence, by `normClass`. This proves
functionality of `GeometricNorm.graph` and hence constancy of the
source tuple on fibers of the map sending $t$ to the augmented
coordinates of $\xi(t)e'$. This last map is a
quotient map followed by a proper map, so `GeometricNorm.extend` gives a
continuous extension `normMap` to the entire target coordinate space.

`norm_related` gives the prescribed values on all geometric pairs related by
the chart. The construction leaves freedom away from the torus parameter
image. Assume in addition that the source twist $\alpha$ has finite
geometric outer order. For a closed source orbit and a rational semisimple target,
`norm_target` proves that equality to the source tuple characterizes
membership in the corresponding target support. Indeed, the target admits a
geometric torus lift, and separation of closed source orbits compares this
lift to the specified orbit. `finite_targetValue` bounds the set of augmented
target values in this support by the finite geometric norm parameters.
For this finiteness assertion only the outer order hypothesis on $\alpha$
is needed, with arbitrary matrix representation $\sigma$.
These results concern geometric conjugacy, with no assertion here about the
finer real stable classes.
