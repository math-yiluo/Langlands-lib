# Detecting maps on cycles by chain endomorphisms

The application motivating this internal lemma is to test a nonzero class
from `VoganProjectiveClass` after passing to nilradical coinvariants in the
study of the standard summands of Vogan, *Representations of Real Reductive
Lie Groups* (1981), Theorem 6.6.15, printed pp. 420–421. The lemma allows
different operators to separate the coefficient from each of the lower
homology modules.

Let $E$ be a nonnegative chain complex of pair modules, with
$d_m:E_{m+1}\to E_m$. Assume that maps $E_m\to E_m$ with image in the
boundaries lift equivariantly through $d_m$. Projectivity of every term
suffices. Let $f:E_n\to C$ be an intertwiner. For each $m<n$ suppose a
chain endomorphism $z$ carries cycles in degree $m$ to boundaries and
satisfies $f z_n=f$. If $f$ is not a boundary in the complex of maps to
$C$, then `exists_cycle_of_not_boundary` gives a cycle on which $f$ is
nonzero. In particular a cocycle satisfying these conditions induces a
nonzero map on homology. The detection argument itself needs no cocycle
condition.

In `partial_homotopy` the induction maintains a chain endomorphism $a$
fixing $f$ by precomposition and a boundary $b$ among maps from $E_m$ to
itself such that $a_m-b$ takes values in cycles. Begin with the identity
and the zero map. Lift $z_m(a_m-b)$ through $d_m$ to a map $g$. The next
endomorphism is $za$ and the next boundary is $g d_m$. The chain map
equation and $b d_m=0$ show that their difference in degree $m+1$ again
takes values in cycles. At degree $n$, vanishing on cycles would give
$f=f a_n=f b$. Postcomposition preserves boundaries, a contradiction.
