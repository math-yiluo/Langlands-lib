# The common calculation for a split character line

`simpleValues_of_neg` derives all of [SimpleValues](SimpleTwist.md) from
[SimpleGeometry](SimpleTwist.md), cyclicity of the two action quotients, a
fixed endoscopic centre consisting of $1$ and one distinct element, and
negation on the split character lattice with a given coordinate to $\mathbb Z$.
It takes [KerOneStatement](KerOne.md) and
[FixedCoordinatesStatement](FixedCoordinates.md) as inputs. The calculation
uses the normalizations in [Global](Global.md).

## The moving quotient

`quotientDet_neg_line` computes the determinant in the definition of $j$.
Write $X$ for the lattice. Since $\theta x=-x$, the integral endomorphism
$1-\theta$ equals $1+1$. After base change to $\mathbb Q$ the resulting
map $d$ still sends $x$ to $x+x$, so its kernel is zero. Evaluating the
induced map on representatives of the quotient by $\ker d$ shows it equals
$2\,\mathrm{id}$. The quotient has dimension one by the zero-kernel
identification, invariance of rank under base change for free modules and
the given coordinate. The absolute determinant is therefore $2$.

## Central and cohomological factors

Write $U$ and $V$ for the fixed ambient and endoscopic centres. Connectedness
gives $c(U)=1$, where $c$ is the index of the identity component. The
description of $V$ gives a unique nonidentity element. The finite group
$V$ has discrete topology since it is a $T_1$ space, so $c(V)=2$.
For each centre, cyclic vanishing makes the localization kernel a singleton.
Thus $k=1$ and the two component comparisons in `FixedCoordinatesStatement`
give $\tau_1(G)=1$ and $\tau_1(H)=2$.

The equalities $V=\kappa_G=U^0\cap Z(\widehat H)$ give the two further
component orders $2$ and imply $V\subseteq U$, so the barred centre has
order one. The outer kernel is the entire automorphism group, and both
$\operatorname{Aut}/\widehat H$ and `centralQuotient` are connected. Their
respective outer order and component orders are all one. Substitution in
[the central factor](Geometry.md) gives $\delta=1\cdot 2^{-1}\cdot 2=1$.
Consequently the Mœglin–Waldspurger coefficient is $j^{-1}=1/2$,
Arthur's is $c(\kappa_G)^{-1}=1/2$, and the Kottwitz–Shelstad coefficient
is $1\cdot 2\cdot 2^{-1}=1$.
