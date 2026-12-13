# The integral retraction onto a simple root group

This gives the retraction used in passing between simple and general integrals
of Casselman (1980), §3, pp. 397–399. It derives compatibility with the compact
level directly from the simple ball data.

Write $u=z x$ with $z$ in the cell radical and $x$ in the integration group. The
pair $(s^{-1}zs,x)$ maps to $s^{-1}u$ under the embedding of the simple cell. Thus
$x$ is unique and varies continuously with $u$. Normality of the cell radical in
$U$ gives multiplicativity. Uniqueness gives the kernel and the identity on the
integration group.

For $u$ in the level, $s^{-1}u$ has zero height. The left factor $s^{-1}zs$ is
unipotent, so $s^{-1}x$ has the same height. On the chart, height is twice the
index of a ball. The zero ball contains the level of the integration group, and
both have volume one. The difference is open by continuity of height and
closedness of the level, so positivity of Haar measure on nonempty open sets
makes it empty. This proves that the projection preserves the level.

`unramifiedSimpleRootGeometry` combines this decomposition with
`rootModuli_of_balls`. The coordinate action is faithful by
`unramifiedRelativeWeylReflections`, so the simple reflections are involutions.
