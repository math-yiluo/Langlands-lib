# Gluing the actions on the stable centralizer

`descentExtension` proves `DescentExtensionStatement`. It implements the
extension from $G_\eta$ to $I_\eta$ in Mœglin–Waldspurger VII.5.2,
p. 814, on geometric points. For a positive parameter and a torus point
$q$ representing its coordinate, the action $\alpha$ on the connected
group is given. Its orbits are locally constant and it agrees on toral
points with Galois transport followed by conjugation by any based lift.

By `MW.Association.split_stable` write a point as $zx$, where $z$ is
ambient central and belongs to the stable group, and $x$ belongs to the
connected group. Such a $z$ is toral by faithfulness of the Weyl action.
The twisted fixed-point equation then implies $\theta(z)=z$. Thus
$\sigma z$ is again central, toral and fixed by the twist, and hence
belongs to the stable group. A based lift acts by $\sigma$ on these
central factors and tests connected membership in both directions by
`MW.Neutral.conjugation` and `MW.Neutral.galois`. Applying the factorization
on either side gives preservation of stable membership in both directions.

For the extension, send $zx$ to $(\sigma z)\alpha_\sigma(x)$. For two
presentations $au=zx$, the point $ux^{-1}=a^{-1}z$ is in the connected
group and is ambient central. On this toral point the prescribed action
is ordinary Galois transport. This proves independence of the presentation.
Centrality gives multiplicativity, and composition can be checked on each
factor. The two orbit maps are locally constant, so their product is too.
If $zx$ is toral then $x$ is toral, which proves agreement on the toral
part. Any extension has the indicated values on both factors, proving
uniqueness.
