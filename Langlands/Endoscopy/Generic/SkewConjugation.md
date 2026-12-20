# Square conjugation of skew nilpotents

`SkewConjugationStatement` supplies the square scaling in the orbital
modulus calculation used for AGIKMS (arXiv:2410.13504v3, Appendix D.3,
pp. 183–184). This is an auxiliary algebraic consequence of the skew
triple construction.

Take a finite-dimensional algebra $A$ over a field $F$ of characteristic
zero. Let $\sigma$ be a unital $F$-linear involution reversing products,
and let $b$ be a unit satisfying $\sigma(b)=\pm b$. Suppose there is a
linear trace $T:A\to F$ vanishing on nilpotents with $T(ac)=T(ca)$ and
with nondegenerate pairing $(a,c)\mapsto T(ac)$. Suppose a group $G$ has
a multiplicative map $\rho:G\to A$ whose image contains each $u$ such
that $u-1$ is nilpotent and $\sigma(u)bu=b$.

For every nilpotent $e$ with $\sigma(e)b+be=0$ and every $t\in F^\times$
there exists $g\in G$ satisfying $\rho(g)e=(t^2e)\rho(g)$. The conjugator
can depend on $t$.
