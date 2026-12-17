# A quotient model from a scheme of origins

`ofOrigins` is the scheme-theoretic part of the component construction. Let
$N\to G$ be an open subgroup of finite type. Suppose $P$ and $C$ are étale
over the field, with $C$ quasi-compact, and there are maps $u:P\to G$ and
$v:P\to C$. The hypotheses on geometric points say that

* every $g$ is uniquely $u(p)i(n)$,
* $v$ is onto, and
* translation by the specified discrete subgroup $D$ preserves the origins
  and the value of $v$, and acts transitively within each fibre of $v$.

The translation map $t:P\times N\to G$ is étale and bijective on geometric
points. The criterion in `LatticeGroupExistence.Etale` makes it an
isomorphism. The projection $q$ is defined by following $t^{-1}$ with
$v\times\mathrm{id}_N$. It is étale because a map between étale schemes is
étale, and it is surjective by the geometric point criterion. The target
$C\times N$ is of finite type.

The formula $q(u(p)i(n))=(v(p),n)$ holds over every test. To show invariance,
first prove $q(d\,u(p))=(v(p),1)$ on $D\times P$. This source is étale over
$k$, so the equation follows from the geometric action hypothesis by
`etale_ext`. Decompose $d\,u(p)=u(p')i(m)$ using $t^{-1}$. Comparison of the
two projections gives $m=1$ and $v(p')=v(p)$, which proves invariance for
arbitrary $u(p)i(n)$ as well.

For two geometric points with equal image, the formula for $q$ gives equal
neutral coordinates and equal values of $v$. Transitivity on origins gives
a translation between the points. `allFibres` extends this to every test,
and `ofProjection` constructs the quotient group and proves the required
sheaf property.
