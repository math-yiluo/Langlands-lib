# One scale for all orbit rectangles

`HasUniformOrbitScale` requires a positive finite scale $r$ realized by a
rectangle of finite positive ambient mass. It also requires

$$
 \kappa(D)\,\xi(O)=\mu(R)\,r
$$

for every orbit rectangle with measurable ambient side $R$ and base side
$O$. The stabilizer side $D$ needs no separate measurability hypothesis.

`HasOrbitRectangleScale.uniform` derives this stronger identity in the
presence of an invariant orbit section. The ambient measure is two-sided
invariant, the stabilizer measure is right invariant and all three measures
are s-finite. For a section $c$, send $(k,x)$ to $j(k)c(x)$.
`IsOrbitRectangle.product_mass` computes the pushforward of the product
measure on each rectangle. By `IsInvariantOrbitSection.rightInvariant` this
pushforward is right invariant. The witnessing rectangle gives equality
with $r\mu$ on a set of positive finite mass, so
`eq_biinvariant_of_rightInvariant` gives equality everywhere.

`exists_uniformOrbitScale` combines this argument with compact exhaustion
from `exists_positive_orbitRectangle` and the measurable section from
`exists_measurable_orbit_section`. Its hypotheses include a conull orbit,
identification of the fibers with stabilizer cosets and preservation of the
base measure by the action of right translations.
