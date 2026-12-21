# Detecting geometric conjugacy over a nonzero algebra

Let $H$ be a group scheme locally of finite type over a field $k$. Let
$K$ be an algebraically closed extension of $k$, and let $K\to B$ be a
map of $k$-algebras with $B\ne 0$. Then
`Langlands.GroupScheme.conjClassesMap_injective_of_isAlgClosed` proves
that extension of coefficients induces an injection
$$
 H(K)/\mathrm{conj}\ \longrightarrow\ H(B)/\mathrm{conj}.
$$

## Lifting a point in the image

The proof derives a lifting criterion from
[`exists_rationalPoint_lift_of_mem_range`](SchemeActionRationalOrbit.md).
Let $p\colon X\to Y$ be a locally finite type morphism of $k$-schemes.
Suppose $y\in Y(K)$ has a lift $z\in X(B)$ after extending coefficients.
Choose a point of $\operatorname{Spec} B$, possible since $B\ne 0$.
Its image under $z$ maps to the underlying point of $y$, since
$\operatorname{Spec} K$ has only one point. The cited lemma now gives a
lift $w\colon\operatorname{Spec} K\to X$ of $y$ by applying the weak
Nullstellensatz to the fibre. The equality $p\circ w=y$ shows that $w$
respects the structure maps to $\operatorname{Spec} k$.

## The conjugation morphism

Given representatives $x,y\in H(K)$, consider
$$
 p\colon H\times_k H\longrightarrow H\times_k H,\qquad
 (g,t)\longmapsto (gtg^{-1},t).
$$
Its source is locally of finite type over $k$, so
`locallyOfFiniteType_of_comp` shows that $p$ is locally of finite type.
A conjugator $g\in H(B)$ from $x_B$ to $y_B$ gives the lift $(g,x_B)$
of $(y,x)$ after extension. Apply the criterion to obtain a lift $(h,t)$
over $K$. The second projection gives $t=x$, and the first gives
$hth^{-1}=y$. This proves equality of the original conjugacy classes.
The argument needs neither affineness of $H$ nor any finiteness condition
on the test algebra $B$.
