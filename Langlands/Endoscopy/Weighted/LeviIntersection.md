# The hyperspecial subgroups of both connected centralizers

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.3,
p. 142, takes a prime-to-$p$ point $\eta$ in the twisted hyperspecial
Levi coset and intersects the two hyperspecial subgroups with the
connected centralizers. `LeviIntersectionStatement` records these
intersections together with the map of integral models between them.

Write $\eta=x\delta$ in `CentralizerPoint`, with $x\in K_M$ and
$\delta$ the origin. `P.leviAdjoint` is the given action of $\delta$
on $M$ followed by conjugation by $x$. The inclusion $m:M\to G$
intertwines this automorphism with $\operatorname{Ad}(\eta)$.
Let $D=G_\eta$ be the identity component of the fixed group supplied
by `P`. There exist a connected fixed group $l:L=M_\eta\to M$ and
a morphism $f:L\to D$ compatible with their inclusions into $G$.

The assertion gives reductive integral models $N$ of $D$ and $R$ of
$L$, with closed maps to the original models of $G$ and $M$ respectively.
The map $f$ extends to a morphism from $R$ to $N$. On integral points
the assertion reads

$$N(\mathcal O_F)=K\cap D(F),\qquad
  R(\mathcal O_F)=l^{-1}(K_M)=f^{-1}(N(\mathcal O_F)).$$

All intersections use inverse images under the indicated maps on rational
points. The extension of $f$ expresses compatibility of the models arising
from the two applications of `IntegralFixedStatement`.
