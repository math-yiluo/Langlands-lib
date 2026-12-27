# The compact measure for Levi induction

The constant term for ordinary induction uses integration over compact
subgroups. For the induction in Arthur, *A stable trace formula I*, §1,
(1.7), and §2, pp. 30–34, `LeviCompactProjectionStatement` identifies the
compact probabilities used by `LeviInduction.PlaceIntegral` with the
projection of an adelic Haar probability. This is a derived comparison
of normalizations.

Let $P$ be a rational parabolic realizing the Levi embedding on one
component. Suppose $K$ is maximal among compact subgroups of the adelic
group of that component and $P(\mathbb A)K$ covers the group. For any
finite set $V$ of places there are local Iwasawa compact subgroups $K_v$
with a continuous surjective homomorphism
$$
\pi: K\longrightarrow\prod_{v\in V}K_v,\qquad k\longmapsto (k_v)_v.
$$
The predicate `LocalIwasawa.ProjectsFrom` requires these coordinate
equalities and the identity
$$
\pi_*dk=\bigotimes_{v\in V}dk_v
$$
for Haar probability $dk$ on $K$ and the local Haar probabilities
`LocalIwasawa.probability`. In particular each $K_v$ is the full image
of $K$ at $v$. Maximality allows the different coordinates to be chosen
independently.

For every `LeviInduction`, the statement also gives a `PlaceIntegral`
whose compact factors come from such adelic subgroups on every source
component. This includes a choice of rational parabolics and local
radical Haar measures. Their scales remain unspecified. Compatibility
with a particular constant term relation is the separate condition
`PlaceIntegral.Realizes` in `UnipotentOriginalPlaces`.
