# Exactness and the two lifts

`presentation` proves `PresentationStatement`, the quotient construction in
T. Kaletha, *Covers of reductive groups and functoriality*,
arXiv 2209.14357v2, Construction 2.3.3, pp. 21–22. We use the hypotheses
and notation of `Langlands.Endoscopy.Cover.Presentation`.

First `pullback_ses` proves topological exactness of the pullback along
$f:H\to T$. The pullback is the closed equalizer of the two maps from
$A\times H$ to $T$. It is locally compact and the compact kernel embeds
as a closed subgroup. The projection $d:A\to T$ is proper by
`compactKernel_proper`. Hence $d\times\mathrm{id}_H$ restricted to the
closed pullback is proper. This map factors as the projection to $H$
followed by $h\mapsto(f(h),h)$. Since $H$ is Hausdorff, the projection
itself is proper. It is then a closed surjection, giving a quotient map,
which is open for topological groups.

The lift of the relation is continuous by continuity of inversion and of
the two input maps. The kernel of the pullback is central since $A$ is
abelian. `splitQuotient` now gives the locally compact Hausdorff central
topological extension. Both lifts are continuous by their coordinate
formulas and the continuity of the quotient. The torus lift preserves
the kernel since $j(d(k))=1$ on its image in $A$. Finally, in the
pullback we have
$$ (1,r(u)j(\bar u))=(\sigma(u)^{-1},r(u))(\sigma(u),j(d(\sigma(u)))). $$
The first factor on the right vanishes in the quotient, giving agreement
of the two lifts on the simply connected torus.
