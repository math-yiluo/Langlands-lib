# Comparing neutral stalks on two presentations of a curve

`neutralStalkTransport` proves `NeutralStalkTransportStatement`. It carries
the neutral component description of Ngô §5.5 to the original parameter
scheme for the finiteness test of §6.1.

Fix a field point $z$ of $Y$. Write $r$ and $r_0$ for the projections
from the test curves at $z$ and $f\circ z$ to the respective curve
families. Pasting `family_isPullback` for $z$ with the given cartesian
square makes the first test curve a pullback of the original family along
$f\circ z$. The second test curve is another such pullback. Uniqueness
of pullbacks gives an isomorphism $e$ over $\operatorname{Spec} K$ with
$r_0\circ e=b\circ r$.

Write $H$ and $H_0$ for the two centralizers on the families.
`FppfTorsor.groupComparison` identifies the test centralizers with
$r^*H$ and $r_0^*H_0$. Using `Descent.pullbackComparison` on both
composites and pulling back the given group isomorphism gives

$$
e^*r_0^*H_0 \simeq (r_0\circ e)^*H_0 = (b\circ r)^*H_0
  \simeq r^*b^*H_0 \simeq r^*H.
$$

Pullback of Picard components along $e$ goes from the original fibre to
the new one. The inverse of the bijection supplied by `picardComponentsIso`
therefore gives the required direction. This uses only the set bijection,
so the first conclusion applies to any field without affineness assumptions.

For algebraically closed $K$, package $z$ as a geometric point. Under the
smoothness and geometric affineness assumptions, `Realizes` identifies the
stalk of `neutralComponentSheaf` there with the Picard component group on
the new fibre. Composing its underlying bijection with the preceding
inverse gives `NeutralStalkComparison` on the original family along $f$.
