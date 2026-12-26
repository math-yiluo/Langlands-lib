# Integral toral parameters and the bounded supports of nonstandard rows

This module states two facts about regular semisimple elements of the rational Lie algebra
of a connected reductive pinned group `A : DiagramPinned F K`, where $F$ is a
non-archimedean local field of characteristic zero, `𝒪[F]` is its valuation ring and $K$
is an algebraic closure of $F$. It also states that the two facts imply
`NonstandardBoundsStatement`, the cutoff hypothesis for Levi triples in
`ComparisonReductionStatement` (module `Langlands.Endoscopy.LieTrace.ComparisonReduction`).

## Integral toral parameters

A toral parameter `X : ToralPoint A.datum K` is a homomorphism from the character group
$X^*(T)$ of the pinned maximal torus to $K$. For $c \in F$, `ToralIntegral A c X` says that
$c\,X(\chi)$ is integral over `𝒪[F]` for every character $\chi$. If $y$ lies in the rational
locus `stableToralClass A.pin X`, then $y$ is conjugate over $K$ to the element of the
torus Lie algebra with coordinates $X$, so the condition says that the scaled element $cy$
has integral toral coordinates.

## The cutoff sets

`ToralCutoffStatement` asserts that for each connected reductive `A` there are subsets
$U_c$ of the rational Lie algebra, one for each $c \in F$, such that

- every $U_c$ is open and closed;
- every $U_c$ is stable under the adjoint action of the rational points;
- an element of the rational locus of a regular toral parameter $X$ lies in $U_c$ exactly
  when `ToralIntegral A c X` holds;
- every element lies in $U_c$ for some nonzero $c \in$ `𝒪[F]`.

Mathematically one may take a faithful finite-dimensional representation $\rho$ of the
group and let $U_c$ be the set of $y$ for which the characteristic polynomial of
$d\rho(cy)$ has coefficients in `𝒪[F]`. The coefficients are polynomial functions of $y$
and `𝒪[F]` is open and closed in $F$, so $U_c$ is open and closed. It is stable under
conjugation. For $y$ in the rational locus of $X$, the eigenvalues of $d\rho(y)$ are the
values $X(\lambda)$ at the weights $\lambda$ of $\rho$. A monic polynomial over $F$ has
coefficients in the integrally closed ring `𝒪[F]` exactly when its roots in $K$ are
integral. The weights of a faithful representation generate $X^*(T)$ and the integral
elements of $K$ form a ring, so membership is equivalent to `ToralIntegral A c X`. The
$k$-th coefficient of the characteristic polynomial of $d\rho(cy)$ is $c^k$ times that of
$d\rho(y)$, so a nonzero $c$ of large valuation puts $y$ in $U_c$.

## Compactness

`ToralCompactnessStatement` asserts that for a connected reductive `A` and $c \neq 0$ the
rational elements of regular toral classes whose parameter satisfies
`ToralIntegral A c X` form a family bounded up to rational conjugacy (`BoundedOrbits`).
Mathematically: such an element is regular semisimple, and its centralizer is a maximal
torus defined over $F$. There are finitely many rational conjugacy classes of maximal
tori defined over $F$. On the Lie algebra $\mathfrak t'(F)$ of one such torus $T'$, the
characters of $T'$ over a finite splitting field $E$ give a linear embedding
$\mathfrak t'(F) \to E^r$ with closed image, and the elements whose coordinates lie in
$c^{-1}\mathcal O_E$ form a compact set. A geometric conjugacy between two elements of a
torus Lie algebra is given by the Weyl group, which permutes the characters, so the
integrality condition does not depend on the choice of torus coordinates.

## The reduction

`NonstandardBoundsReductionStatement` asserts that `ToralCutoffStatement` and
`ToralCompactnessStatement` imply `NonstandardBoundsStatement`. The idea is as follows.
Finitely many of the open sets $U_c$ cover a compact set $C$ of the first Lie algebra, and
the product of their scalings is a single $c$ for which every row with a conjugate of one
of its points in $C$ has $c$-integral parameter. The $K$-linear map `LeviTriple.lieMap`
and its inverse move integrality at the cost of a fixed nonzero scaling $d$, because their
matrix coefficients in bases of the character lattices are algebraic over $F$. The rows
selected are those whose transported parameter satisfies `ToralIntegral` for the scaling
$dc$; on the second side they are recognized by the open and closed set $U_{dc}$, and the
compactness statement bounds both sides. The other orientation is symmetric.
