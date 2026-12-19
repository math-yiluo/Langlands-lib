# Independence of the inertia trivialization

`change_trivialization` is the representative comparison needed for
`ArithmeticTorusClassStatement`. It applies to any lift in the absolute
Galois group. Suppose that $b$ and $c$ both trivialize the restriction of
$z$ to inertia, and a point $t$ over the maximal unramified field and a
cocharacter $y$ witness `HasUnramifiedValue` for $b$.

The two trivialization equations show that $b^{-1}c$ is fixed by inertia.
The proof of `descend` evaluates this point on the affine coordinate ring.
All its coordinates belong to the inertia fixed field, so restricting the
codomain gives a point $u$ there extending to $b^{-1}c$.
For the chosen Galois element $s$, the new point is $u^{-1}t\,s(u)$.
Compatibility of extension with conjugation proves the representative
identity. Surjectivity of the projection to inertia coinvariants supplies
a cocharacter representative of its Kottwitz image.

Extension of points is injective, so every witness for $c$ has this same
point. The linear map `toFull` factors the full coinvariant projection
through the inertia coinvariants. Kottwitz equivariance and the restriction
formula for the residual action imply that $u$ and $s(u)$ have the same
image after `toFull`. Their contributions cancel, giving the full class
of $y$ for every witness.
