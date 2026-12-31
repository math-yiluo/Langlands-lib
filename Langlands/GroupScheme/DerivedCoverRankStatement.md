# Split rank of the simply connected derived cover

`Langlands.GroupScheme.DerivedCoverRankStatement` concerns a connected
reductive group $G$ over a field. Write $Z$ for its scheme-theoretic
center and $C$ for a simply connected cover of its derived subgroup.
Then
$$
\operatorname{rk}_{\mathrm{split}} G =
\operatorname{rk}_{\mathrm{split}} C + \operatorname{rk}_{\mathrm{split}} Z.
$$
Moreover, if $G$ is quasi-split, then $C$ is quasi-split.

This internal statement combines the central isogeny description of a
maximal split torus with the behavior of quasi-splitness under passage
to the adjoint quotient and lifting across a central isogeny. Its use in
comparing two cocharacter centralizers with isomorphic centers is that
the center terms cancel in the rank difference. The full center is used
so the comparison needs no choice of a connected component.
