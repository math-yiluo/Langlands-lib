# Gluing equivariant maps from a fixed torsor

`Langlands.GroupScheme.FppfTorsor.cartierSectionStatement` proves
`CartierSectionStatement` from `TorsorPatchSection`. For a flat group
scheme $G$ over a scheme $S$, a fixed fppf $G$-torsor $P$, and a
$G$-scheme $Z$ affine over $S$, restriction gives a bijection from
equivariant maps $P\to Z$ to matching pairs over an `IsCartierPatch`.
The base is arbitrary. Neither $P$ nor $G$ needs to be affine over $S$,
and the proof allows a nonflat map $D\to S$.

The affine argument comes from the case of affine targets in A. Bouthier
and K. Česnavičius, *Torsors on loop groups and the Hitchin fibration*,
arXiv copy p. 22, Proposition 2.2.12 and (2.2.12.1), source
`bouthier-cesnavicius-2022-loop-torsors`, SHA-256
`ec4b02a2b0821c28646c94699fa4b7eae24c5a07ed48ed1baecf1004934564b7`.
There the gluing problem is for sections on a flat scheme. In the
application here the flat scheme is $P$ and the scheme of which we take
sections is $P\times_S Z$. The Lean proof establishes the needed ring
square directly from the Cartier hypotheses.

## Cancellation on an affine chart

First take any flat $X\to S$. Its pulled-back ideal is invertible, so
`charts` gives an affine open cover on which it has one generator.
Write $V=\operatorname{Spec} A$ for a chart with generator $t$ and
$V\times_S D=\operatorname{Spec} B$ with ring map $j:A\to B$.
The second scheme is affine because $D\to S$ is affine. By `openEq` the
part over $U$ is the principal open of $t$, and its inverse image in the
second scheme is the principal open of $j(t)$.

Both $t$ and $j(t)$ are regular. In fact `regular` shows that a global
generator of an invertible ideal on an affine scheme locally divides a
regular generator, so its annihilator vanishes by the sheaf axiom.
For $B$, `cartierOnSecond` pulls back the given invertible ideal on $D$
along the flat projection $V\times_S D\to D$.

By the inverse of the given isomorphism over the divisor, `divisorLift`
factors the immersion of the divisor of $t$ through $V\times_S D$.
Consequently, if $j(t)$ divides $j(x)$, then $x$ restricts to zero on
this divisor. The kernel of restriction is $(t)$, so $t$ divides $x$
(`reflect`). Thus if $j(x)=y j(t)^n$, one can take a factor of $t$ out
of $x$ and cancel $j(t)$ in $B$ at each step. Induction in `cancelPowers`
gives $x=c t^n$ and $j(c)=y$.

Now take compatible ring maps from a ring $R$ to $A[1/t]$ and $B$.
For each element of $R$ write its first image as $x/t^n$ and its second
as $y$. Agreement in $B[1/j(t)]$ gives the preceding equality in $B$
by injectivity of localization. The element $c$ therefore lifts both
images. Injectivity of $A\to A[1/t]$ shows that these lifts preserve
the ring operations and are unique. This is the construction in `descend`.

## Gluing and the action diagram

`affineGlue` realizes the ring map as a morphism to an affine target.
`chartGlue` uses the affine scheme $Z\times_S V$ as target and checks
that the resulting map is a section over $V$ by testing its projection
on the principal open. The predicate `Matching` expresses agreement on
all test schemes mapping to both pieces over $X$. `Agrees` tests that
a chart map recovers a specified map on one piece.

`CartierGluing.hom_ext` uses the same localization injectivity chart by
chart to detect equality of maps $X\to Z$ over $S$ by restriction to $U$.
The intersections of the charts are flat over $S$, so this uniqueness
gives compatibility on intersections. In `glue`, `Scheme.Cover.glueMorphisms`
assembles the maps, and `agreeCover` checks the restrictions on both
pieces by pulling back the cover.

Finally `matching` lifts each overlap test to $K$ by the cartesian
square. `restrictPatch_e_fst` identifies the projection to $P$ after
transport by the patch isomorphism. The projection to $D$ is determined
by the map to $K$, so `Patch.Section.comm` gives the required agreement.
Using flatness of $P\to S$, the preceding construction now supplies a
map $P\to Z$. The two maps in its action diagram have flat source
$G\times_S P$. By `injMap` it suffices to compare them over $U$. After
the product comparison isomorphism for pullback, this is exactly the
equivariance of the given map over $U$ (`isModHom`). The same uniqueness
on $P$ gives injectivity of restriction.
