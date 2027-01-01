# The torus map and ordinary indices in MW VII.5

`ParticularAdjoint` gives coordinates for the torus part of the projection in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.5.2, p. 815 and VII.5.3, pp. 817–818. The intended application is at the
exceptional pair in VII.9.7, pp. 931–932. For a frame `A` and pair `p`, use
`m := A.read p.mu` and the torus of `A.frame`. The construction works at
any target point, with no regularity assumption.

## The restriction map

An adjoint dual torus has character lattice the coroot lattice on the
original side. We use the active orbit coordinates for this lattice, with
the orbit sums and scales of `TwistedElliptic.EndoscopicRoots` and the
sign test of `TwistedElliptic.CentralWeylReduction`. These are the
coordinates for the centralizer comparison of vol. 1, III.6.2, pp. 380–381.
Specifically `a.active m` requires the norm root at `m` to be $-1$ in type
3 and $1$ otherwise. In the fixed torus of the simply connected cover,
`Lattice m` is the integral span of the corresponding `a.prePair.2`. The
weight is $d_a N\check\alpha$ with $d_a=2$ in type 2 and $1$ otherwise.
We keep the integral span without saturation. Identifying these coordinates
with a particular pinned centralizer still requires its root comparison.

`Point m` consists of complex characters of this lattice. `includeWeight`
uses `toTorusX`, induced by the inclusion $j$ of the fixed torus and the
cover map $r$. The quotient `π m` restricts characters along this map.
`π_surjective` follows by extending a complex character along the injective
lattice map. For `π_invariant`, the twist commutes with $r$ and fixes $j$,
so precomposing by the twist has no effect on any of these characters.
For each active orbit, `π_weight` computes
$$
 (\pi_m t)(d_a N\check\alpha)
 =t\left(r_*\left(d_a\sum_{i=0}^{\ell_a-1}
                    \theta^i\check\alpha\right)\right).
$$
Indeed `a.norms.2` gives the orbit sum after applying $j_*$, and composition
preserves natural multiples. The right side evaluates the torus component
of the twisted element in the original torus.

## Constructing the projection

`Chart` retains the faithful homomorphism into the matrix dual group needed
for these coordinates. `Table` specifies the allowed pairs of a point and
a subgroup over the Weil group. Each pair comes with an actual
`StandardEndoscopicDatum` whose matrix element is the embedded point and
whose subgroup is the specified one. Equality of the matrix elements and
subgroups implies equality of indices by injectivity of the embedding and
of the indexing equivalence `e`.

Choose the tags and extension subgroups on triples before forming the row
bijections. In particular the tags can be `a.mark K b rest` for the pinned
position and section of `ParticularProjection`. Given membership `hit` in
the table, `Table.project` sends $z$ to the index of
$(\pi_m(\mathrm{tag}(z_1)),\mathrm{extn}(z))$ via the inverse of `e`.
Applying `e` recovers both entries. This gives `point_project`,
`group_project` and, by the restriction calculation, `weight_project`.

For a `DescentComparison.Data` using this projection, `Table.labels` uses
the composite of restriction and the matrix embedding. `Table.reads` proves
`Labels.Reads` at every triple by the element field of the table.
Conversely `weight_of_reads` recovers the scaled formula from this reading
by cancelling the faithful embedding. These conclusions require the chart,
the realizing data and the specified indexing. The module does not construct
the geometric Weil subgroups, establish membership in the table, or assert
that a freely chosen comparison uses this projection.
