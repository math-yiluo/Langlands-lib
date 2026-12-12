# Decay for differential systems indexed by a finite algebra

`Langlands.Analysis.FiniteAlgebraDifferentialVanishingStatement` concerns a homomorphism
$p:A\to B$ of commutative complex algebras for which $B$ is a finite $A$-module.
Let $I$ be an ideal of $A$ with $A/I$ finite-dimensional over $\mathbb C$.
Suppose a complex-linear map $T:B\to (\mathbb R\to\mathbb C)$ satisfies
$T(p(a)b)=0$ for every $a\in I$ and $b\in B$. For a fixed $z\in B$ assume

$$
(Tb)'(t)=T(zb)(t)\qquad(b\in B,\ t\in\mathbb R).
$$

If each $Tb$ tends to zero at both ends of the line, then $T=0$.

This internal formulation isolates the finite-module and decay argument in
Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116
(1966), Lemma 64, printed p. 76, used for Theorem 11 on p. 78. There the
annihilator has finite codimension and its extension gives a system of differential
equations along the split directions. Here one restricts attention to a single
line and assumes decay for every member of the family. The finite module and
annihilator give a finite-dimensional image closed under differentiation. A
nonzero such image would contain a differentiation eigenvector, incompatible
with decay at both ends. This version needs no expansion in exponential polynomials.
