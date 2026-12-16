# Simultaneous generic lissity

`LisseCohomology ℓ K` means that every ordinary cohomology sheaf of $K$ is locally free over the condensed $\overline{\mathbb Q}_\ell$ coefficient ring on the pro-étale site. Here `ProEtale.IsLocallyFree` uses a pro-étale cover with a finite free module on each member. The condition concerns cohomology sheaves and makes no assertion about a splitting of $K$.

`GenericLissityStatement` concerns a nonempty reduced scheme $X$ of finite type over a perfect field. For every prime $\ell$ and each object $K$ of `Db ℓ X`, some irreducible affine open $U$ is smooth of relative dimension $d$ over the field for some $d\in\mathbb N$, and the [pullback](ImmersionSupport.md) of $K$ to $U$ has lisse cohomology. Irreducibility includes nonemptiness. When $X$ is reducible, this open may lie in just one component.

This is an internal geometric input for middle truncation on an open. It combines the dense smooth locus over a perfect field with the stratifications from constructibility. Boundedness permits a single open for all degrees. No purity or comparison between the two perverse bounds is asserted here.
