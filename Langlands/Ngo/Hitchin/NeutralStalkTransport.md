# Neutral stalks on a cartesian family of curves

`NeutralStalkTransportStatement` connects the family description of
components in Ngô, *Le lemme fondamental pour les algèbres de Lie*
(Publ. Math. IHÉS 111, 2010), §5.5, pp. 98–99, to the geometric test in
§6.1, p. 104. A pointed scheme over an algebraically closed field can
map to a parameter scheme over the original field.

Take parameter families $a$ over $Y$ and $c$ over $D$, and a morphism
$f\colon Y\to D$. Assume the two families of curves form a cartesian
square over $f$, and the centralizer on the first family is isomorphic
to the pullback of that on the second family.

* For each $z\colon\operatorname{Spec}K\to Y$ the component sets at
  $z$ and at $f\circ z$ are in bijection. The two test curves are
  isomorphic over $K$, with corresponding groups. This assertion permits
  any field $K$.
* Suppose the first coefficient group is smooth and the centralizers on
  geometric test curves are affine. Let a representation on an abelian
  group and a family of subgroup pairs on $Y$ determine the neutral
  relations. If the resulting étale quotient realizes the Picard
  components for $a$ via a system of geometric homomorphisms, then
  `NeutralStalkComparison` holds for $c$ along $f$. In particular the
  underlying set of each geometric stalk is in bijection with the actual
  Picard component set over $f\circ z$.

This second conclusion concerns sets because the application is a
finiteness test. The two presentations of the curve use the same
geometric field even when the original bases differ.
