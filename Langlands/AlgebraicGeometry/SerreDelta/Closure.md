# Extending a numerator over a valuation ring

Let $R$ be a valuation ring with fraction field $K$, let $Y$ be an
$R$-scheme, and write $i:Y_K\to Y$ for the generic fibre map.
Let $J$ define a finite relative divisor on $Y$. A numerator $H$ on
the generic fibre satisfies

$$
J_K\subseteq H,\qquad H^2\subseteq J_K H.
$$

`SerreDelta.extend_numerator` constructs a numerator $I$ with $I_K=H$
such that $V(I)$ is flat over $R$.

Take $I$ to be the ideal of the schematic image of $V(H)\to Y$.
The generic fibre map is a flat quasi-compact monomorphism, so pulling
this ideal back recovers $H$. The first inclusion gives $J\subseteq I$ by
adjunction. Thus $V(I)$ is finite over $R$, in particular affine.
The map from $V(H)$ to this image is schematically dominant. On global
sections it embeds the coordinate ring of the image into a $K$-algebra.
Every nonzero element of $R$ acts invertibly there, so the coordinate
ring has no $R$-torsion. The flatness criterion over a Bézout domain
gives the asserted flatness.

It remains to extend the quadratic inclusion. The product lemma
`flat_product` gives flatness of $V(JI)$ over $R$. Its generic fibre
is schematically dense by flat base change from
$\operatorname{Spec}K\to\operatorname{Spec}R$. Consequently $JI$ equals
the contraction of its restriction to the generic fibre. By adjunction
the required inclusion $I^2\subseteq JI$ follows from $H^2\subseteq J_KH$.

## Realizing a specialization

`SerreDelta.valuation_bridge` starts with field-valued points $a,b$
of a scheme $A$ over fields $K,L$ respectively, with the image of $a$
specializing to the image $y$ of $b$. The specialization map on stalks
followed by evaluation at $a$ gives a ring map $\mathcal O_{A,y}\to K$.
Factor it through a valuation subring $V$ of $K$ so the map to $V$ is local.
The resulting $c:\operatorname{Spec}V\to A$ restricts to $a$ on the
generic point and sends the closed point to $y$.

Choose a point over the two closed points in
$\operatorname{Spec}V\times_A\operatorname{Spec}L$. Its residue field $F$
provides compatible maps to both schemes, with equal composites to $A$.
This allows comparison over $F$ for arbitrary choices of the two lifts.
