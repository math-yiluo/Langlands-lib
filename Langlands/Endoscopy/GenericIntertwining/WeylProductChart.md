# A product homeomorphism for Weyl quotients

The integral of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §1.7, uses a left
quotient of the target radical. This module derives a chart for the
two-step factorization in §2.3 from a nesting condition and choices of
representatives. It continues the calculation of `WeylProductMeasure`.

Use the lifts $w=ba z$ with $z$ central in the source Levi, the successive
radicals $N_D,N_E,N_F$ and quotients $X,Y,Z$ of `WeylProduct`. Assume
$$
wN_Dw^{-1}\cap N_F\ \subseteq\ bN_Eb^{-1}\cap N_F .
$$
Suppose $u,v$ are continuous sections on $X,Y$ and
$b u(x)b^{-1}v(y)$ lies in $N_F$. `homeomorph` proves that taking its
class in $Z$ gives a homeomorphism $X\times Y\to Z$.

For $n\in N_F$, take $y=[n]_Y$. Removing $v(y)$ on the right and
conjugating back gives `firstRep`, namely $b^{-1}n v(y)^{-1}b\in N_E$.
Nesting ensures independence of $y$ from the representative of $[n]_Z$.
Conjugating the difference of two first representatives by $b$ then
gives the difference of the original representatives in the kernel of
the projection to $Z$. This proves that the pair of classes descends.
The two inverse laws follow by cancelling the second representative and
using the section laws. Continuity follows from continuous multiplication,
the two sections and the quotient topology.

For right-invariant measures as in `measurePreserving_of_mass`,
`measurePreserving_of_box` only needs regularity of the product and of the
target measure, with the Borel structures on the product and target.
The homeomorphism transports regularity to the pushforward. Equality
of the volume of one box image with the positive finite product of the
factor volumes therefore suffices.

`patch` takes the image of the part of the target radical in a subgroup
$K$ of the ambient group. If $b\in K$ and the sections take the two
patches into $K$, both chart formulas preserve membership in the
corresponding patches. `image_patch` thus identifies the image of this
box. For open $K$ the patches are open, and `measurePreserving_of_unit`
applies when all three have measure one. These are conditional volume
criteria. The splitting and self-dual measure in AGIKMS need a separate
volume computation for each realization.
