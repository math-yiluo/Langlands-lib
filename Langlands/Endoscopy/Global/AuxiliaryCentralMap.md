# From a central product to a map on the dual groups

The central generation condition in `AuxiliaryRatio.CompatibleLifts` and the
centre coordinates in `ZPair.DualRealization` motivate constructing the map
of auxiliary groups one factor at a time. `AuxiliaryCentralMap` describes
the algebraic input for this construction. One can take $X$ to be the old
dual group and $C$ to parametrize the centre of an auxiliary dual group. The
source and target matrix dual groups are denoted by $A$ and $B$ below.

Write $i:X\to A$, $a:C\to A$ for the two source realizations and $j,b$
for their target counterparts. Suppose the images commute across each pair,
that the images of $a,i$ generate $A$ by products, and that
$$
 a(c)=i(x)\quad\Longleftrightarrow\quad b(c)=j(x).
$$
Only the pair mapping to $A$ needs to generate its ambient group. If all
four maps are injective, `ofCenters` deduces this equivalence from a common
choice of $c$ giving the two equalities for each $x\in Z(X)$. Indeed, either
equality implies $x\in Z(X)$ by commutation and injectivity on $X$.
Uniqueness on the corresponding copy of $C$ identifies the parameter.

The product homomorphisms from $C\times X$ have equal kernels by the displayed
equivalence applied with $x^{-1}$. Descending the second along the surjective
first gives `hom` with
$$
  a(c)i(x)\longmapsto b(c)j(x).
$$
Kernel equality also proves injectivity, and generation proves uniqueness
among homomorphisms with the prescribed values on both factors.

Assume the four maps are continuous, the two parameter groups are sigma
compact topological groups and $A$ is closed in its complex general linear
group. Then $A$ is locally compact. The open mapping theorem for sigma
compact groups shows the source product map is a quotient map. Continuity of
the descended homomorphism follows by composing with this quotient map.

`Intertwines` asks that for each element of a parameter set and each Galois
element there is one new parameter giving both conjugated images. With
this condition separately on $C$ and $X$, conjugating the displayed product
shows that `hom` intertwines the two section actions. `sectionMap` packages
this result for use with `SectionMap.extend`. The centre coordinates, the
realizations and the compatible section actions are inputs here.
