# Chamber paths and projection of the orbit heights

`RaoChambersStatement` collects two consequences of chamber geometry for
weighted orbits. The path implements the induction by separating walls in
Arthur, *The local behaviour of weighted orbital integrals*, §4, proof of
Lemma 4.1, pp. 240–241. The projections supply the intermediate Levi
heights for the [modified weight expansion](LeviWeight.md) used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195. Both statements use the Euclidean root model of
[GMFamilies](../../LinearAlgebra/GMFamilies.md).

For a root set $Φ$ and a Levi space $a$, identify a chamber with its set of
positive roots in $Φ$. For any chambers $P,Q$ on $a$, `ChamberPathStatement`
gives a finite path from $P$ to $Q$. Each step is adjacent along a simple
restricted root of the earlier chamber. The only roots that may leave at a
step lie in $P\setminus Q$, and those entering lie in $Q\setminus P$.
Consequently each root in the symmetric difference changes sign exactly once.
Several roots may change sign at the same wall. The path of length zero is
allowed. To construct the path, choose a point of $Q$ and, until reaching
$Q$, cross a simple wall negative on this point. Each crossing removes a
nonempty set of separating roots without introducing new ones.

Let $H$ be a family on the chambers of $a$ with $-H$ a positive orthogonal
set. `CoarseHeightsStatement` asserts that for each intermediate Levi space
$L$ there is a family $T$ on its chambers with $-T$ positive orthogonal and
`HeightsUnder Φ Φ L a T H`. Thus if $C$ is a chamber on $L$ and $P$ is a
chamber on $a$ containing $C$, then $T(C)$ is the orthogonal projection of
$H(P)$ to $L$. The values away from chambers are immaterial.

Indeed, choose a refining chamber for each $C$. Along a path between two
refinements of $C$, each crossed root vanishes on $L$, so the projected
values agree. Between refinements of adjacent chambers on $L$, the crossed
roots either vanish on $L$ or restrict to positive multiples of the oriented
wall vector when taken positive on the earlier side. Summing the projected
jumps of $-H$ gives the required nonnegative multiple for $-T$.
