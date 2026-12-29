# Lifting components along a split geometric specialization

`Langlands.Ngo.Local.geometric_reduction` extends the construction of
[`centralReduction`](CentralReductionProof.md) to a base scheme $S$ with
a geometric point $l:\operatorname{Spec} K\to S$ for algebraically closed $K$.
Let $p:C\to S$ and $a:\operatorname{Spec}R\to C$. Write
$s:\operatorname{Spec}K\to\operatorname{Spec}R$ for the specified point
and take $u:\operatorname{Spec}R\to\operatorname{Spec}K$ with
$u\circ s=\mathrm{id}$ and $p\circ a=l\circ u$. Then $b=a\circ s$ lies over $l$.

Let $Z/S$ be a group scheme locally of finite type, set $W=Z\times_S C$,
and let $f:W\to J$ be a homomorphism over $C$ with $H=a^*J$ smooth and
affine. A point $x$ of $Z$ over $l$ gives a map
$t_x=(x\circ u,a)$ to $W$. The section of $H$ associated by
`baseChangeBasePointsEquiv` to $f\circ t_x$ retains the projection formula
$\operatorname{pr}_Z\circ t_x=x\circ u$.

Suppose $b^*f$ is surjective on connected components. To lift a class of
$L(K)/L^\circ(K)$ with $L=s^*H$, embed it into the components of $L$ via
`rationalComponentEmbedding` and transport it along the pullback isomorphism
$E:L\simeq b^*J$. Choose a component above it in $b^*W$. This group is locally
of finite type over $K$, so
[`pointComponent_surjective_of_isAlgClosed`](../../GroupScheme/AlgebraicallyClosedComponentProof.md)
gives a $K$-point $y$ of that component.

Project $y$ to $Z$ to obtain $x$. The map $t_x\circ s$ and the projection
of $y$ to $W$ agree on both factors of the pullback, by $u\circ s=\mathrm{id}$
and $a\circ s=b$. The identities `reduction_fst` and `map_fst` therefore
identify the reduction of the section, transported by $E$, with $(b^*f)(y)$.
The map on components induced by $E$ has a left inverse induced by $E^{-1}$.
Its injectivity and that of `rationalComponentEmbedding` give equality in the
original quotient. This proves the surjectivity for `reductionComponent`
without a Henselian hypothesis on $R$.
