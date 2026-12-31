# Integral coboundaries after twisting by a lattice

Suppose $E/F$ is a finite Galois extension of number fields and $w$ is
unramified above a finite place $v$. Let $G=\operatorname{Gal}(E_w/F_v)$
and let $U_w$ be the valuation units. For any representation $D$ of $G$
free over the lifted integers, `integral_coboundary` writes each cocycle
with values in $U_w\otimes D$ as $g\mapsto gx-x$ in the same module.

The proof uses a uniformizer fixed by $G$ to retract $E_w^\times$ onto $U_w$.
The retraction kills the fundamental class since $H^2(G,U_w)=0$ by
`isZero_H2_localUnits_of_ramificationIdx`. The finite invariant theorem and
`localTateClass` supply the Tate class hypotheses. By `freeTensorCup`,
every element of $H^1(G,E_w^\times\otimes D)$ is a cup product of that
class with a degree $-1$ Tate class of $D$. Naturality of the tensor cup
product therefore makes the twisted retraction zero in degree one.
Since the composite with the twisted inclusion is the identity on the
cohomology of $U_w\otimes D$, that group vanishes. Finally the description
of the kernel of `H1π` gives the stated formula on representatives.

More generally `integral_vanishing` proves the same vanishing in every
positive degree $n$. The proof uses the same cup product argument with
Tate degree $n-2$ on the lattice. In particular $n=2$ gives integral
primitives of two-cocycles.
