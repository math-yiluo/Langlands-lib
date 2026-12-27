# Adjoint translation on rational classes

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §5.6 and Proposition 7.5, especially the argument on p. 389 following (7.5.3).

`SingularAdjointStatement` gives the class permutation and character calculation for a stable orbit over a nonarchimedean local field $F$ of characteristic zero. Fix a separable closure $K$ and give $\Gamma=\operatorname{Gal}(K/F)$ its Krull topology. Let $I$ be a connected reductive $F$-group equipped with an elliptic maximal $F$-torus.

Let $\Gamma$ act on a group $S$ by automorphisms, with each orbit map $\sigma\mapsto\sigma(g)$ locally constant. Let $S$ and $\Gamma$ act on a set $V$ with $\sigma(g\cdot v)=\sigma(g)\cdot\sigma(v)$. The base point $x\in V^\Gamma$ is fixed by the centre of $S$, and its stabilizer in $S$ is identified equivariantly with $I(K)$. In the semisimple application the action is conjugation and the full centralizer is connected.

The rational classes, the $S^\Gamma$-orbits in $(S\cdot x)^\Gamma$, form a finite set. A fixed dual centre point $\kappa$ defines a weight $W$ there. At the class of $g\cdot x$ this is `singularPairing` on the class of $g^{-1}\sigma(g)$ in $I$. On geometric lifts $t$ of rational adjoint elements, characterized by central Galois discrepancies, the value at $t\cdot x$ defines a character $\chi$. The map $g\cdot x\mapsto tg\cdot x$ induces a permutation $p$ of rational classes satisfying
$$
W(p(c))=\chi(t)W(c).
$$
If $\chi(t)\ne 1$ then $\sum_c W(c) B(c)=0$ for any invariant family $B(p(c))=B(c)$. The intended $B$ is the signed orbital integral before weighting. Finding such a lift and verifying invariance of the orbital terms are separate steps in Proposition 7.5.
