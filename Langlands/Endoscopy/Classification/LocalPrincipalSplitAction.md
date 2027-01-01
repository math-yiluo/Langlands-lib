# Split general linear coordinates of the principal source

`PrincipalCuts.SplitActionStatement` gives the source representation used
for the paired cuts in `LocalPrincipalPairedCut`. It is a calculation with
the split general linear scheme, motivated by the twisted Levi terms in
Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, equations (A.2) and (A.3). The twist uses
the signed antidiagonal convention of `Langlands.Endoscopy.GLTwist`.

Let $F$ be a field and $e:\overline F\to K$ an $F$-algebra isomorphism
from `AlgebraicClosure F` to a field $K$. For $G=\mathrm{GL}_{n,F}$ put
$J_{ij}=(-1)^i$ when $j=n-1-i$ and zero otherwise, indexing from zero.
The [scheme automorphism `SplitGL.pinned n F`](AubertPinned.md) is the
contragredient followed by
the inner automorphism given by the rational point with matrix $J$.
For a geometric point, `splitMatrix` passes to the corresponding test
point over $\operatorname{Spec}\overline F$, evaluates the matrix of
global sections, and applies $e$ entrywise.

The statement asserts that this last map $a$ is bijective and carries
extension of a rational point to scalar extension of its matrix under
`rationalPointsEquiv`. The rational and geometric automorphisms in these
coordinates both act by $g\mapsto J(g^{-1})^tJ^{-1}$. Under $a$, the
action of $\sigma\in\operatorname{Aut}_F(\overline F)$ is entrywise
application of $e\sigma e^{-1}$.

For a block shape $B$, suppose $i:M\to G$ has subgroup functor range
equal to the centralizer of the standard cocharacter with weight $-j$
on block $j$. A geometric point of $G$ then belongs to the image of
the base change of $i$ on geometric points exactly when its matrix
under $a$ lies in `B.leviSubgroup K`. This identifies the geometric
source Levi from the stated range hypothesis. The norm chart and the
ordinary side of the comparison require additional data.
