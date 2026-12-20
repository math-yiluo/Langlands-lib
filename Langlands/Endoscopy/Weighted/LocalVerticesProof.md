# Existence and independence of the local vertices

Module `Langlands.Endoscopy.Weighted.LocalVerticesProof`, namespace
`Langlands.Endoscopy.Weighted`, universes `u` (the local field) and `v` (the vertex space).

`localVertices` proves `LocalVerticesStatement.{u, v} G M B i` from
[LocalVertices](LocalVertices.md) for every nonarchimedean local field $F$, group schemes
$G$, $M$ over $F$ with $G$ affine over $F$, integral model $B$ of $G$ and homomorphism
$i:M\to G$. The statement and its hypotheses are unchanged and no premise is added. Assume
that $G$ is connected reductive, that some rational parabolic $p_0:P_0\to G$ has a rational
Levi $l_0:M\to P_0$ with $l_0\gg p_0=i$ (composition in diagram order, as in Lean), and
that every such parabolic satisfies $P(F)K=G(F)$, where $K=B(\mathcal O_F)$.

## Charts with the same image have the same height

Let $C$ and $D$ be two `LocalParabolic` charts with
`SubgroupFunctor.range C.p = SubgroupFunctor.range D.p`.

1. *A comparison map* (`LocalParabolic.exists_hom_of_range_eq`). Both inclusions are closed
   immersions, since parabolics are closed subgroups, hence monomorphisms over
   $\operatorname{Spec} F$. `SubgroupFunctor.exists_factor_of_range_le` gives
   $\varphi:C.P\to D.P$ with $\varphi\gg D.p=C.p$. Then
   $(C.l\gg\varphi)\gg D.p=C.l\gg C.p=i=D.l\gg D.p$, and since $D.p$ represents its range,
   `IsRepresentedBy.hom_ext` cancels it: $C.l\gg\varphi=D.l$.

2. *Characters do not see the choice of retraction*
   (`LocalParabolic.retract_comp_character`). For a rational character $\chi$ of $M$, the
   homomorphisms $C.\mathrm{retract}\gg\chi$ and
   $(\varphi\gg D.\mathrm{retract})\gg\chi$ from $C.P$ to $\mathbb G_m$ both restrict to
   $\chi$ on the Levi $C.l$, because $C.l\gg C.\mathrm{retract}=\mathbf 1$,
   $C.l\gg\varphi=D.l$ and $D.l\gg D.\mathrm{retract}=\mathbf 1$ (`retract_spec`).
   `IsRationalLeviSubgroup.exists_unipotentRadical_retraction` supplies a unipotent radical
   $r:U\to C.P$ for which the multiplication $M\times U\to C.P$ is an isomorphism, and
   `hom_eq_to_splitTorus_of_levi`, applied with the split torus $\mathbb G_m$
   (`isSplitTorus_gm`), shows that the two homomorphisms are equal.

3. *Equal heights* (`LocalParabolic.height_eq_of_range_eq`). Given $g\in G(F)$, the covering
   of $C$ writes $g=C.p(b)\,k$ with $b\in C.P(F)$ and $k\in K$. The point $\varphi(b)$ of
   $D.P(F)$ has $D.p(\varphi(b))=C.p(b)$, so it is an Iwasawa factor of $g$ for $D$ as well.
   By `height_eq` for both charts, $C.\mathrm{height}(g)$ and $D.\mathrm{height}(g)$ are the
   valuation heights of $C.\mathrm{retract}(b)$ and of $D.\mathrm{retract}(\varphi(b))$. The
   value of a valuation height at $\chi$ is minus the integer valuation of $\chi$ at the
   point. By `rationalCharacterValuation_characterRestrict` these two valuations are the
   valuations at $b$ of the pullbacks of $\chi$ along $C.\mathrm{retract}$ and along
   $\varphi\gg D.\mathrm{retract}$, and by step 2 these pullbacks coincide.

## Independence of the list

Let $D$ and $E$ be two `LocalParabolics` lists, and fix $\pi$, $dv$, $H\le i(M(F))$ and a
point $q=Hg$ of the quotient. For an index $a$ of $D$, completeness of $E$ applied to the
chart $D_a$ gives an index $b$ of $E$ whose parabolic has the same subgroup functor. By the
previous section $D_a$ and $E_b$ have the same height at $g$, so the vertex
$\pi(-H_{D_a}(g))$ is also a vertex of $E$ (`LocalParabolics.vertex_mem_range`). By symmetry
the two families of vertices have the same set of values (`LocalParabolics.range_vertex`).
The argument uses completeness of both lists but not the distinctness of their subgroup
functors; in particular the order of enumeration and the first parabolic play no role.

`weight_vertices` identifies the weight of the descended family at $Hg$ with the weight of
the family $a\mapsto \pi(-H_{D_a}(g))$ for each list. `arthurWeight` is the Haar volume of
the convex hull of the set of values, so the two weights are equal.

## Existence of a list

Let $S$ be the set of subgroup functors `SubgroupFunctor.range D.p` of all charts $D$
(the private `parabolicImages`).

1. *$S$ is finite.* `leviParabolicFinite`, applied to $G$ and the given $(p_0,l_0)$, gives
   $N$ such that every family of rational parabolics with rational Levi $M$ embedded through
   $l_0\gg p_0=i$ and pairwise distinct images has at most $N$ members. If $S$ were
   infinite, `Set.Infinite.natEmbedding` would give $N+1$ distinct elements of $S$; charts
   realizing them form such a family of $N+1$ members, a contradiction.

2. *Enumeration.* $S$ contains the image of the chart built from $(p_0,l_0)$ and the given
   covering, so its cardinality is $n+1$ for some $n$. Enumerate $S$ by
   `Fintype.equivFin`, and let chart $a$ be a chart whose image is the $a$-th element. The
   images of the charts are the enumerated elements, so they are pairwise distinct. Given a
   rational parabolic $p:P\to G$ with rational Levi $l:M\to P$ and $l\gg p=i$, the covering
   hypothesis makes $(P,p,l)$ a chart, so `SubgroupFunctor.range p` lies in $S$ and is the
   image of the chart with the corresponding index. This is completeness.

The derivation is internal to the Library: it combines the Library results named above
and follows no separate source.
