# Intersections of complex Weyl orbits with root lines

For a reflection root $\alpha$ with coroot $H$ and reflection $s$, the
intersection of the orbit of $x$ with $x+\mathbb C\alpha$ consists of
$x$ and $sx$, which may coincide. This provides a complex version of the
root-line argument for comparing exponents on a wall.

The proof uses the invariant quadratic form
$$
Q(y)=\sum_{w\in W} ((wy)(H))^2
$$
defined by `corootOrbitSquare`. Right multiplication permutes the terms.
The pullback of a coroot by a Weyl element is a coroot, so every term at
$y=\alpha$ is the square of a Cartan integer by
[RegularReflectionOrbit](RegularReflectionOrbit.md). The identity element
contributes four. Thus $Q(\alpha)\ne0$.

Put $y=x+c\alpha$. Expanding summand by summand gives
$$
Q(y)+Q(sy)-Q(x)-Q(sx)=2c(c+x(H))Q(\alpha).
$$
If $y$ belongs to the orbit, the left side vanishes. Hence $c=0$ or
$c=-x(H)$, proving `eq_or_reflection_of_smul` without a reality assumption
on the parameter.

For the indexing $w\mapsto w^{-1}\nu$, reflection acts by right multiplication
on indices. When the orbit map is injective, the two possible indices are
therefore $w$ and $ws$. A zero coroot value would make the two parameters
equal, contrary to freeness since the reflection moves its own root.
