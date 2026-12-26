# The ordinary invariant of a strongly regular rotation

Fix a reference plane chart of signs $z$, its complexification $E$, and an ordered list $a$ of circle values. `IsRotationInvariant` records a **representative** $b$ of the ordinary torus invariant. It requires a complex special orthogonal conjugator $g$ from the reference rotation to the complexification of the real target $\delta$, with $g^{-1}\bar g=E.\mathrm{rotate}(b)$. Thus $b\sigma(b)=1$, where $\sigma(u)_i=\overline{u_i}^{-1}$.

Suppose the type D denominator is nonzero and at most one value is self-inverse. The [full-orbit theorem](ProductRealFullOrbit.md) supplies a chart of signs $r$ for any real point geometrically conjugate to the reference rotation. Its complexification $B$ has the same complex orientation as $E$ and the same ordered angles realize $\delta$.

## Computation

The transition $T$ from $E$ to $B$ has determinant one. For any special conjugator $g$, the isometry $T^{-1}g$ centralizes the reference rotation. By the [centralizer calculation](ProductRealStrongRotation.md) it is a unique rotation $E.\mathrm{rotate}(u)$. Conversely every such product gives a conjugator. Applying the [transition cocycle formula](RealEllipticStableStatement.md) yields `RotationMark.invariant_iff`, with exactly the representatives

$$
b=\iota(r/z)\,\sigma(u)/u, \qquad u\in(\mathbb C^\times)^{m+1},
$$

where $\iota$ includes signs as complex units. The image as $\delta$ varies is obtained by allowing precisely the tuples $r$ with as many positive planes as $z$. This uses `RotationMark.signature` and `exists_rotationMark`.

## Comparison

For two such representatives $b,c$, `IsRotationInvariant.conjugate_iff` identifies real special orthogonal conjugacy of the targets with $b/c=\sigma(t)/t$ for some $t$. Indeed, for marks $r,q$ the ratio is $\iota(r/q)$ times a coboundary. If it is a coboundary, each sign of $r/q$ is a positive real norm and hence one. Equality of the marks characterizes real conjugacy by [the plane classification](ProductRealOrbitLabels.md). Conversely equal marks cancel the sign term. This argument concerns ordinary conjugacy and uses only the first, Galois, coordinate of a torus boundary.
