# Detecting points by norms and primitive covectors

Let $A$ be a commutative and cocommutative bialgebra over a field $k$ and
let $a:A\to C_p(k)$ be an algebra homomorphism. For a field extension
$K/k$ with the compatible $k$-algebra structure on $C_p(K)$,
`HasTrivialPointNorms a K` imposes a condition at every allowed $s$ with
$0<s<p$ and $s\ne p^{-i}$ for all natural $i$. There must be a number $d$
invertible in $k$ and $d$ points $v_i:A\to C_p(K)$ with convolution product
one, together with functions $w_i:\mathbb Q\to K$ satisfying
$$
w_i(0)=w_i(s)=1,\qquad [T^t]v_i(x)=w_i(t)\,[T^t]a(x)
$$
for every $x,t$, using the scalar inclusion in the last expression.

Suppose $A$ is finite-dimensional, $p$ is prime, $k$ is perfect of
characteristic $p$, and the series of $a$ is projectable.
`eq_one_of_projectPoint_eq_zero` proves that under the norm condition,
vanishing of `projectPoint` implies that $a$ is the identity point.
The argument transfers the criterion in `CartierSeriesDetection` from
series to points via the coefficient functionals of `CartierPointSeries`.

Write $D=\operatorname{Hom}_k(A,k)$ and $E=\operatorname{Hom}_k(A,K)$,
both with convolution multiplication. Postcomposition with $k\to K$
gives a ring map $D\to E$. A linear retraction $K\to k$ induces an
additive retraction $E\to D$ which respects multiplication by elements of
$D$, as seen by writing the coproduct as a finite sum of pure tensors.

For each $v_i$, weight the coefficient functionals of the series of $a$
after extension to $E$. This preserves the support bound. Evaluating the
resulting series coefficientwise on any $x$ gives $v_i(x)$. This relation
between series and points respects products by tensor induction on the
coproduct of $x$, since the finite set of contributing pairs of exponents
for the product of series suffices at every evaluation. It also respects
the identity by compatibility of the scalar maps. Thus the product of the
weighted series is one. The series criterion now shows that the series of
$a$ is one, and injectivity of `pointSeries` finishes the proof.
