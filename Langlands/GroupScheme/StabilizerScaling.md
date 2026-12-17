# Lifting a commuting action to the schematic stabilizer

Suppose two group schemes $G,H$ over $S$ act on $Z$ by $b,d$ and
their actions commute. For the universal stabilizer $I$ of $b$,
`IsStabilizerScaling` specifies the formula
$$t\cdot(g,x)=(g,t\cdot x)$$
on arbitrary tests over $S$. This is the general action underlying
scalar dilation of the Lie algebra centralizer in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§2.1–2.2.

`stabilizerScaling` constructs the map $H\times_S I\to I$ by the
universal property of the stabilizer. Commutation keeps the group
element in the stabilizer of the new point. The two projections detect
the action laws and uniqueness.

For a test scheme $T$ with $t\in H(T)$ and $x\in Z(T)$,
`IsStabilizerScaling.isPullback` identifies the family pulled back by
$x$ with that pulled back by $t\cdot x$. Applying the inverse of $t$
provides the universal lift. When $G$ is locally of finite type over
$S$, `IsStabilizerScaling.dimension` applies the fibre dimension formula
for a pullback to each presentation of this family, giving equal
topological Krull dimensions at the two images of every point of $T$.
