# Finite tests on weight cones

For a finite family $d_i$ of linear forms on a real vector space $E$, put
$g(x)=\sum_i\max(d_i(x),0)$. A function satisfies `OnCones` if it is
positively homogeneous, including at scalar zero, and additive on pairs
$x,y$ for which $d_i(x)d_i(y)\geq 0$ for every $i$. The gauge $g$ itself
has these properties by the two cases of equal weak signs.

`rays` consists of the vectors with $g(x)=1$ that are uniquely determined
among these unit vectors by their sets of positive and negative indices.
The set is finite by injectivity into the pairs of subsets of the index
set. Assuming $g$ is strictly positive off zero, `positive_on_ray` shows
that if a function satisfying `OnCones` is positive somewhere, it is
positive at some member of `rays`.

Choose a positive witness with the smallest number of nonzero weight
values, then scale it to have gauge one. Suppose there were another unit
vector with the same signs. Name the two $x,y$ with $f(x)\geq f(y)$, so
$f(x)>0$ and $x$ still has minimal support. Take $t$ to be the smallest
ratio $d_i(x)/d_i(y)$ over their common support. It is positive, and
$z=x-ty$ has strictly smaller support. The vectors $z,ty$ have compatible
signs, so

$$
1=g(z)+t,\qquad f(x)=f(z)+t f(y).
$$

Since $x\ne y$, normalization implies $z\ne0$. Thus $t<1$, forcing
$f(z)>0$, a contradiction.

This elementary construction supplies a finite set of tests for bounds on
shifted highest weights involving sums of positive weight evaluations.
It uses only sign patterns and requires no choice of inner product.
