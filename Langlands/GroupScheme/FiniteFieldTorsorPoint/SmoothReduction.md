# Smooth reduction on geometric points

Let $G$ be a commutative group scheme locally of finite type over a
perfect field $k$. `Langlands.GroupScheme.GaloisPoint.SmoothReductionStatement`
asserts that there is a smooth commutative group scheme $H$ locally of
finite type and a closed immersion of groups $j:H\to G$ with image all
of $|G|$. If $G$ is quasi-compact, so is $H$. The induced map
$f:H(\bar k)\to G(\bar k)$ is bijective. Moreover, with $c_H,c_G$ the
projections to the respective quotients by neutral geometric points,
there is a group isomorphism $e$ of these quotients with
$e(c_H(p))=c_G(f(p))$ for all $p$.

The geometric construction is the reduced subgroup in
`Langlands.GroupScheme.ReducedSubgroup`. It is smooth over a perfect
field, and commutativity descends along its inclusion by cancellation.
Every geometric point factors uniquely through the reduction. To see why
these factorizations preserve and reflect membership in the neutral
subgroup, use the homeomorphism of the underlying spaces carrying the
identity to the identity. A point factors through the open identity
component exactly when its image belongs to that connected component.
Thus the bijection on points descends to the indicated quotient.

This auxiliary statement is motivated by Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §8.1.6, p. 138. In the finite field case the
subgroup allows one to use the restriction of a smooth group action
to a reduced invariant closed subset while retaining the geometric
translations and their component characters.
