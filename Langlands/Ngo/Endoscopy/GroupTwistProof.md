# The group law on a twist of a group scheme

`Langlands.Ngo.groupTwist` proves `GroupTwistStatement`. Let $\rho$ be a
right étale torsor over $X$ under a discrete group $D$, let $D$ act on a
group scheme $Y$ over $X$ by group scheme automorphisms $a$, and let $B$
be any twist of the underlying scheme of $Y$ for the induced action
(`TwistedGroup.spaceAction a`). Assuming `TwistMapStatement`, the bundle
of $B$ carries a group object structure for which every chart
$y\mapsto[s,y]$ is multiplicative:
$$
[s,x\cdot y]=[s,x]\cdot[s,y].
$$
No affineness, finiteness or commutativity hypothesis is used. This is
the descent of the group law in the construction of quasi-split forms in
Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ.
Math. IHÉS **111** (2010), §1.8, pp. 17–18; the proof below only uses the
chart description of `TwistedSpace`.

## Auxiliary twists

`TwistedSpace.prodAction` lets $D$ act factor by factor on a product
$Y\otimes Z$ in the cartesian monoidal category of schemes over $X$. For
twists $B$ of $Y$ and $C$ of $Z$, `TwistedSpace.prod` is the twist of
$Y\otimes Z$ with bundle $B\otimes C$, whose chart sends a point to the
pair of the charts of its two coordinates (`prod_chart_lift`).
`TwistedSpace.trivial` is the twist of a scheme with the trivial action,
with the identity charts.

## Descending the structure maps

The multiplication $\mu$, unit $\eta$ and inverse $\iota$ of $Y$ commute
with every automorphism $a(d)$, since $a(d)$ is a morphism of group
objects (`mul_equivariant`, `one_equivariant`, `inv_equivariant`; the
inverse case uses `GrpObj.comp_inv` and `GrpObj.inv_comp`).
`TwistMapStatement` applied to $\mu$ from $B\otimes B$ to $B$, to $\eta$
from the trivial twist of the unit object to $B$, and to $\iota$ from $B$
to $B$ gives morphisms `lawMul`, `lawOne` and `lawInv`. Their defining
property, evaluated on charts, reads
$$
\mathrm{lawMul}([s,x],[s,y])=[s,x\cdot y],\qquad
\mathrm{lawOne}=[s,1],\qquad \mathrm{lawInv}([s,x])=[s,x^{-1}]
$$
(`chart_lawMul`, `chart_lawOne`, `chart_lawInv`).

## The group of points

For a test scheme $T$ over $X$, `Points H B T` is the set of morphisms
$T\to B$ with the operations induced by `lawMul`, `lawOne` and `lawInv`.
Restriction along a morphism of tests preserves them
(`restrictPoint_mul`, `restrictPoint_one`, `restrictPoint_inv`). In a
frame $s$ on $T$ the chart `chartPoints` is surjective and preserves the
operations. Each group axiom is an equality of morphisms out of $T$.
By `EtaleRightTorsor.hom_ext` it suffices to check it after restriction
to tests admitting a frame. There every point is a chart value, and the
axiom follows from the same axiom in the group of points of $Y$. This
gives the `Group` instance on `Points H B T`.

`pointsFunctor` is the resulting presheaf of groups. By definition $B$
represents its underlying presheaf of sets (`pointsRepresentableBy`, with
the identity bijection). `GrpObj.ofRepresentableBy` then gives the group
object structure `lawGrpObj`. Its multiplication is the product of the
two projections in the group of points of $B\otimes B$, which is
`lawMul`. Hence the product of two points in this structure is computed
by `lawMul` (`lawGrpObj_mul`). Combined with `chart_lawMul` this is the
multiplicativity of the charts asserted by `GroupTwistStatement`.
