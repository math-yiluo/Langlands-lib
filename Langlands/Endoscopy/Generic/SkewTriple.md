# Skew triples for nilpotent operators

`SkewTripleStatement` is an algebraic step toward the square conjugations
used in the orbital scaling calculation for AGIKMS (arXiv:2410.13504v3,
Appendix D.3, pp. 183–184). It adapts the Euler element argument of
`Langlands.Algebra.JacobsonMorozov` to infinitesimal isometries by using
a trace pairing on the ambient algebra.

Let $A$ be a finite-dimensional algebra over a field $F$ of characteristic
zero, with an $F$-linear involution $\sigma$ reversing multiplication.
Take a unit $b$ satisfying $\sigma(b)=b$ or $\sigma(b)=-b$. Assume a linear
trace $T:A\to F$ vanishing on nilpotents with $T(ac)=T(ca)$ and such that
$T(ac)=0$ for every $c$ implies $a=0$. Call $a$ skew if $\sigma(a)b+ba=0$.

For each skew nilpotent $e$ there are skew elements $h,f$, with $f$
nilpotent, satisfying

$$[e,f]=h,\qquad [h,e]=2e,\qquad [h,f]=-2f.$$

Here the bracket is the commutator. The equations include the zero case.
The nilpotence of both $e$ and $f$ allows the use of finite exponentials
in constructing conjugations.
