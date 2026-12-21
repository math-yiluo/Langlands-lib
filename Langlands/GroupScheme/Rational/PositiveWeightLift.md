# Realizing the first positive weight at a rational point

Let $H$ be smooth affine over a field $k$, with a cocharacter $\chi$.
Give its regular functions the convention
$f(\chi(t)u\chi(t)^{-1})=t^m f(u)$ for weight $m$, on all coefficient
algebras. Let $z\in\operatorname{Lie}(H)$ have weight $r>0$.
`TorusActionCoordinates.exists_point_of_positive_weight` gives a single
$p\in H(k)$ with

$$
f(p)=f(1)\quad(m<r),\qquad
f(p)=f(1)+d_1 f(z)\quad(m\le r)
$$

for every function of weight $m$ in the indicated ranges. Here $d_1 f(z)$
is the coefficient of $\varepsilon$ at the dual-number point of $z$.
`mem_unipotent_of_nonpositive` shows that even agreement just in weights
$m\le 0$ puts $p$ in the subgroup contracted by $\chi$.

## Polynomial coordinates

The construction derives from the [polynomial presentation of a cyclic
weight subgroup](CyclicWeightCoordinates.md) and the [graded span
calculation](TorusWeightPolynomial.md). First work with a corepresented group
functor whose coordinate algebra is formally smooth and of finite type over
$k$, acted on by a split torus, and a nonzero exponent $a$. The cyclic
subgroup condition here refers to the allowed weights $na$ with $n\ge r$.
Outside these weights the point agrees with the identity on homogeneous
functions. The coordinate algebra of this subgroup is polynomial in
homogeneous generators of degrees at least $r$, with degree counted in
multiples of $a$.

`Corepresented.exists_point_of_cyclicTail_dual` assigns to each generator
the second component of its value at the given dual-number point of this
subgroup. The polynomial presentation realizes these assignments over $k$.
Every restricted function of degree $r$ lies in the linear span of the
generators, by `mem_span_of_mem_graded`. Indeed, a product of two or more
positive-degree generators has degree at least $2r$. Span induction therefore
identifies the value of every such function with its prescribed second
component.

## From a tangent vector to a contracted point

For the conjugation action of $\mathbb G_m$ take $a$ corresponding to the
identity character. The weight condition on $z$ makes the derivative vanish
on every other weight than $ra$ by `infinitesimalCoordinate_comp_eq_zero`.
Reduction of $z$ modulo $\varepsilon$ is the identity, so its dual-number
point satisfies the cyclic weight subgroup condition. The preceding
construction gives the desired $p$. In weight $r$, evaluation at the
identity is zero by `IsHomogeneous.counit_eq_zero`. In smaller weights both
the derivative and the difference from identity evaluation vanish.

To prove contraction, take the positive semigroup, which in these
coordinates is the cyclic set starting at $1$. The polynomial presentation
makes the corresponding closed subgroup connected. The subgroup is stable
and has the required Lie image, so `le_semigroupSubgroup_of_hasLieImage`
puts it inside the positive semigroup subgroup. The [dynamic unipotent
comparison](../Dynamic/UnipotentWeightFiltration.md) identifies the latter
with the contracted subgroup. The eigenfunction test for the closed
subgroup is precisely agreement at the identity in nonpositive weights,
since every character of $\mathbb G_m$ is an integral power.
