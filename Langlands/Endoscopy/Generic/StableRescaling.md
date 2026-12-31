# A common normalization for the ordinary stable sum

`StableRescalingStatement` gives the ordinary counterpart of the
[normalization in the signed chart](SignedGeometricRows.md). It removes
the separate centralizer and factor conditions of
[StableRayRowsStatement](StableRayRows.md) by constructing a change of
measures and using the unweighted sum.

Let $G$ be a connected reductive affine group scheme locally of finite
type over a characteristic-zero nonarchimedean local field $F$. Let $P$
be a Lie kernel for a unitary additive character with `LieTrace.Converges`
and coherent measures on the regular tori. Fix points $p_c\in G(F)$ and
a normalized identity-twist datum $T$ for the ambient measure of $P$,
with representatives forming a class system for the geometric conjugacy
classes of the $p_c$ over a separable closure.

There is a positive scale function on $G(F)$. The simultaneous change
$T_0$ of centralizer measure, quotient measure and factor by
`rescaleTwisted` preserves normalization and every matching relation.
For each representative $y$, whenever its centralizer equals the
stabilizer of a regular Lie point $v$, the centralizer measure in $T_0$
and the measure of $P$ at $v$ have equal pushforwards to $G(F)$.
This uses uniqueness of Haar measure up to scale and coherence for the
identity conjugator. Set $T'$ equal to $T_0$ with all factors replaced
by one. Only the simultaneous change to $T_0$ asserts preservation of
matching.

Take a Lie exponential chart $e$ with zero mapping to one and a family
of regular Lie orbital rows $A$. Suppose the points of row $q$ represent
exactly once the rational orbits in the geometric Lie class of $x$,
with input weights one, common orbit dimension $d$ and codimension $r$.
Write $B$ for `rows P hp A hA q`, which includes the Lie discriminant
factors. Suppose $t_l\in F^\times$ tends to zero and $e(t_l^2 x)$ lies
in the geometric class of $p_{c_l}$ eventually. For each test $\varphi$,
write $f_l$ for the chart transport of its regular dilation of degree $d$
at $t_l$. Then eventually
$$
 D^{1/2}(p_{c_l})\,\operatorname{ordinarySum}(T',c_l,f_l)
  = |t_l|_F^{-2r} B(\varphi),
$$
where $D^{1/2}$ denotes `twistedDiscriminantFactor` for ordinary
conjugation and the absolute value is the Haar modulus. The single
factor outside the sum comes from constancy of the discriminant on
the geometric class of the small exponential.
