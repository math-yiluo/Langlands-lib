# The integral transition cocycle of a compatible loop class

`Langlands.GroupScheme.Loop.exists_transition_cocycle` constructs the cocycle
used in `exists_class_of_cocycle`. Let $k$ be a commutative ring and $G$ an
affine, flat group scheme locally of finite presentation over $k[[t]]$.
Suppose a map $A\to B$ of commutative $k$-algebras induces a faithfully flat
map $R=A[[t]]\to S=B[[t]]$. Let $g\in G(B((t)))$ have the same framed class
after any two coefficient extensions from $B$ agreeing on $A$.

Write $U=\operatorname{Spec}S$, $V=\operatorname{Spec}B((t))$ and
$j:V\to U$ for the puncture. Regard $g$ as a point $g'$ over $V$ of the
base change of $G$ to $\operatorname{Spec} R$ via `sectionsEquiv`. The
conclusion gives a cocycle $\xi$ on $U$ over $\operatorname{Spec}R$ such
that for every pair $a,b:Z\to V$ over $\operatorname{Spec} R$,
\[
  \xi(ja,jb)=g'(a)^{-1}g'(b).
\]
The order of the factors comes from `ofLoop_rel_iff` for framed left torsors.

## A point on the ordinary double overlap

Put $D=S\otimes_R S$ and let $l,r:S\to D$ be the two maps. They agree on
$t$. The element $t$ acts injectively on $S$ by the coefficient shift,
so it also acts injectively on $D$ by flat base change. Consequently
$D\to L=D[1/t]$ is injective. The maps $l,r$ extend to maps
$m,n:B((t))\to L$. We want to extend $m(g)^{-1}n(g)$ to a point over $D$.

Use $D$ itself as a coefficient algebra. The maps from $B$ given by
$l,r$ on constants agree on $A$. By `ofLoop_map_rel` and `ofLoop_rel_iff`,
their coefficientwise images of $g$ have integral ratio over $D[[X]]$.
By `exists_discOverlap_map` the two coefficientwise maps from $S$ factor
through a common $w:D\to D[[X]]$ carrying $t$ to $X$. The extension
$v:L\to D((X))$ of $w$ therefore carries $m(g)^{-1}n(g)$ to this integral
ratio, by uniqueness of maps from the localization.

`exists_of_discOverlap_integral` shows that each element of $L$ mapping
into $D[[X]]$ under $v$ comes from $D$, by reflection of divisibility by
powers of $t$. Applying `AffinePointDescent.exists_affineMap_eq_of_square`
to the coordinates of the ratio gives the desired point $d\in G(D)$.
Only injectivity of $D\to L$ is needed for the coordinate lift. The
argument uses neither reducedness of the coefficient rings nor injectivity
of $w$.

## From the point to a cocycle

The tensor product gives the pullback describing pairs of maps to $U$.
Pulling $d$ back along the map specified by each pair produces a natural
family, by uniqueness in this pullback. Localizing along the first factor
identifies $\operatorname{Spec} L$ with the pullback of this overlap along
$j$. Thus on pairs of maps to $V$ the family has the required formula.
The identification on sections commutes with precomposition by projection
to the original group, as verified in `sections_naturality`.

It suffices to check the cocycle law at the three projections of the triple
product of $U$ over $\operatorname{Spec} R$. This product is flat over the
base and the group is separated. By `Framed.ext_on_puncture`, equality
can be checked after puncturing the base. All three projections then factor
through $V$ by `puncture_isPullback`. The formula there gives the cocycle
law by cancellation of the middle value of $g'$. Naturality pulls this
identity back to arbitrary tests.
