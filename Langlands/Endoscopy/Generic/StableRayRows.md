# Evaluating a stable row along a contracting ray

`StableRayRowsStatement` specializes the [ordinary row evaluation](OrdinaryRayRows.md)
to the measures and discriminants of a Lie kernel. It gives the ordinary
side of the comparison in [PrincipalRayStatement](PrincipalRay.md).

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ a
connected reductive affine group scheme locally of finite type
over $F$. Fix a unitary additive character, a Lie kernel $P$ satisfying
`LieTrace.Converges`, and an open partial homeomorphism $e$ from the
rational Lie algebra to $G(F)$. Its source contains zero, $e(0)=1$, and
$e$ realizes the Lie exponential throughout the source. Assume the torus
measures of $P$ are coherent. Conjugation carrying one regular stabilizer
to another must transport their measures, viewed in $G(F)$.

Take a family $A$ of finite orbital rows whose points are all regular.
Fix a row $q$ whose points represent exactly once the rational orbits in
the geometric Lie class of $x$ over a separable closure. All weights in
this row are one and all orbit dimensions are $d$. Write $d+r$ for the
Lie algebra dimension. The row `rows P hp A hA q` uses the kernel quotient
measures and includes the absolute Lie discriminant square roots.

Let $T$ be transfer data with identity twist, normalized for the ambient
Haar measure of $P$. Its representatives form a class system for a
relation $N$ at all indices. Let $c_l$ be a sequence of indices and
$t_l\in F^\times$ tend to zero. Make two eventual assumptions.

* For all sufficiently large $l$ and every $y\in G(F)$, $N(c_l,y)$
  holds exactly on the geometric group class of $e(t_l^2 x)$.
* For all sufficiently large $l$ and every representative $y$ at $c_l$,
  the factor at $(c_l,y)$ is `twistedDiscriminantFactor` for the adjoint
  action of $y$. There is a regular Lie point $v$ whose stabilizer equals
  the centralizer of $y$. The centralizer measure assigned by $T$ and the
  stabilizer measure assigned by $P$ at $v$ have equal pushforwards to
  $G(F)$ under the respective inclusions. The point $v$ may vary with $y$.

For each fixed Schwartz–Bruhat test $\varphi$ and all sufficiently large
$l$, `ordinarySum` for $T$ at $c_l$ on the chart transport of
`regularDilation` of degree $d$ by $t_l$ equals
$$|t_l|_F^{-2r}\, (\operatorname{rows} P\, hp\, A\, hA\, q).\mathrm{value}(\varphi).$$
Here $|\cdot|_F$ is the Haar modulus. The threshold may depend on the test.
The [exponential class comparison](OrdinaryRayClasses.md) and coherence
explain why no choice of a common reference volume in local coordinates
appears in these hypotheses.
