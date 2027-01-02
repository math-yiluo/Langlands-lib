# Particular triplets and the dimension of the derived cover

`DescentGeometry.particularHost` proves
[`ParticularHostStatement`](ParticularHost.md). The models come from
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.2, pp. 379–380 and 382. Vol. 2, VII.1.1, p. 749, sets
up the number field case, and VII.3.3, p. 790, applies the same
construction there.

## The rational witnesses

`particular_iff_host` packs the witnesses of `X.Particular` into a
`Host X` and reads them back by projection. The equality `X.a = 1`
concerns the given cocycle. The rational point $a$ of $G=X.\mathrm{group}.G$
changes the origin of the twisted space. In both directions the same
isomorphism $e:G\simeq\operatorname{Res}_{E/F}H$ satisfies

$$
e\circ\operatorname{Int}(a)\circ X.\mathrm{twist}
= (\operatorname{Res}_{E/F}\theta)\circ e.
$$

## Passing through the derived subgroup

For each diagram in `Triplet.ParticularDiagram`, the numbering of the
simple roots has positive length. The lengths are $n+1$ for $n\geq3$,
$2n-1$ for $n\geq2$, $6$ and $4$. Taking the inverse image of index
zero gives a simple root. Its pinned vector is nonzero by
`RootPinning.rootVector_ne_zero`, so `factor_pos` gives
$0<\dim_E\operatorname{Lie}(H)$.

Write $d:D\to G$ for `X.group.d` and $K=\overline F$. Choose an
$F$-embedding $\tau:E\to K$. Since $E/F$ is finite separable,
`AffineWeil.embeddingProductIso` composed with the scalar extension of
$e$ identifies $G_K$ with the product of the groups $H_\sigma$ over all
such embeddings. Projection $q:G_K\to H_\tau$ has a section
$j:H_\tau\to G_K$ given by `piSingle` in these coordinates.

The simply connected group $H$ is semisimple. By `semisimplePerfect`,
its identity map exhibits its derived subgroup. Applying
`derivedSubgroup_baseChange_eq_of_field` to this map and to $d$ shows
that the corresponding derived inclusions over $K$ are the identity of
$H_\tau$ and $d_K:D_K\to G_K$. In `factor_le_derived`, functoriality
(`IsDerivedSubgroup.map`) therefore factors $j$ through a morphism
$m:H_\tau\to D_K$. Since $q\circ d_K\circ m=1_{H_\tau}$, the
underlying morphism of $m$ is monic. Its Lie map is injective.
Invariance of Lie dimension under field extension for smooth connected
affine groups (`SubgroupProductOrbit.lie_dimension_baseChange`) now gives

$$
\dim_E\operatorname{Lie}(H)
=\dim_K\operatorname{Lie}(H_\tau)
\leq\dim_K\operatorname{Lie}(D_K)
=\dim_F\operatorname{Lie}(D).
$$

Finally `X.group.π` is the given central isogeny from `X.group.sc` to
$D$. Both groups are smooth and affine, so
`Lie.finrank_kernel_eq_of_isogeny` identifies `X.dimSC` with the last
dimension. This proves positivity using the particular witnesses alone.
