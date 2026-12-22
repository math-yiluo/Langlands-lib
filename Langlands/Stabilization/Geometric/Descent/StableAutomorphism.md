# Realization of a stable component on a quasi-split descendant

Arthur, *A stable trace formula II. Global descent formulas*, §1 p. 14,
uses the action of the rational points of the component quotient on the
stable unipotent indices of a quasi-split centralizer. See also (2.9) in
§2 p. 25. `StableAutomorphismStatement` isolates a derived algebraic input
for constructing this action. It is stated here without proof.

Over any field $K$ of characteristic zero, let $p:A\to B$ be an fppf
quotient of connected reductive groups by an induced central torus. Write
$C$ for the full centralizer of $s\in B(K)$. Suppose $k:D\to A$ represents
$p^{-1}(C^\circ)$ and $D$ is connected reductive and quasi-split. Then
every $c\in(C/C^\circ)(K)$ admits a $K$-automorphism $e$ of $D$ with
`RealizesComponent` at $c$. This means there exists $g\in A(\bar K)$
with $p(g)\in C(\bar K)$ of class $c$ such that
$$k(e(y))=gk(y)g^{-1}\qquad(y\in D(\bar K)).$$
The formulation only requires reductivity and quasi-splitness of the
specified descendant, so it needs no separate semisimplicity hypothesis.

The reason for this formulation is that two geometric lifts of a given
component differ by a geometric point of the descendant. In particular
`stableLifts.discrepancy` proves that $g\sigma(g)^{-1}$ belongs to that
descendant by applying the kernel test to the quotient of the lift and its
Galois conjugate. Thus the outer action is rational. The expected
realization uses a Galois-stable pinning of the quasi-split descendant to
adjust the geometric conjugation by an inner automorphism. The statement
requires rationality of the resulting automorphism alone.

The module proves the identity, composition and inverse rules for
`RealizesComponent` by multiplying or inverting the geometric conjugators.
For the trivial component the kernel test puts the conjugator in the image
of $D(\bar K)$, so cancellation of the inclusion proves geometric innerness.
