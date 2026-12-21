# Regular support after averaging over the split centre

`KPRankTwoRegularSupportStatement` gives the support conditions needed
for geometric truncation in rank two, twist zero. Fix a covering degree
$n>0$ and a Haar measure on the positive real multiplicative group.
Let $b$ be a function on the pure infinite cover whose closed support
projects to regular semisimple matrices at every infinite place. Let $k$
be an anti-genuine function on the full cover. Whenever $k(gy)$ is
nonzero with $g$ in the pure infinite cover and $y$ in the finite
cover, require $b(g)$ to be nonzero.

Take continuous compactly supported tests $F$ on the determinant
norm-one group and $U$ on the quotient by the lifted split centre.
Assume they equal the following normalized split averages.

* For $F$ use the ordinary joint test with the Weyl-ratio pullback
  `kpArchRegularPullback` of $b$ in infinite coordinates and arbitrary
  prescribed finite factors, with normalization $1$.
* For $U$ use $k$ with normalization $n$.

Each rational class with a conjugate where $F$ is nonzero has regular
semisimple $n$-th power. Each rational class with a conjugate of its
lift where $U$ is nonzero is regular semisimple. Also $U$ transforms
under the coefficient group by the inverse character.

This criterion comes from invariance of regularity under conjugation
and scalar multiplication. The Weyl factor in the numerator detects
singular powers on the ordinary side. On the cover the condition on
$b$ detects singular elements directly. The coefficient action commutes
with split averaging.
