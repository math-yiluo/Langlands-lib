# Descent of the torus quotient in an unramified diagram

The map (2) on p. 70 of the 15 May 2006 manuscript of Waldspurger's
*L’endoscopie tordue n’est pas si tordue* occurs in the proof of §5.9(ii).
Its rationality is condition (5) on p. 26. This diagram is used in
*À propos du lemme fondamental pondéré tordu*, §5.4, pp. 151–152.

Let $K=F^{\rm sep}$ for a characteristic-zero nonarchimedean local field
$F$ and write $\sigma$ for `diagramFrobenius F`. Let $S,T$ be maximal
$F$-tori of $G$ and $B,U$ maximal $F$-tori of $H$. Over $K$, suppose
$c:S\to T$ and $d:B\to U$ are isomorphisms induced by conjugation by
$g$ and $h$ respectively. An $F$-automorphism $\theta$ of $G$ fixes
$g$ and restricts to $\alpha$ on $T$ and $\beta$ on $S$.

Write $q$ for `diagramExtensionPoints` of a geometric homomorphism
$\xi:T_K\to U_K$. This uses the rational points after base change to
act on the original groups' $K$-points. Assume `IsDiagramQuotient`,
meaning that $q$ is onto with kernel $\{a\alpha(a)^{-1}:a\in T(K)\}$.
Assume inertia fixes $g,h$ and commutes with $q$. Identify each torus
with its image. The Frobenius compatibility in
`DiagramQuotientDescentStatement` requires that for $x,y\in T(K)$,
\[
 y=\operatorname{Int}(g\sigma(g)^{-1})(\sigma x)
 \quad\Longrightarrow\quad
 \sigma(q(x))=\operatorname{Int}(\sigma(h)h^{-1})(q(y)).
\]
For $x=c(a)$ one can take $y=c(\sigma a)$. Thus this is the condition
on the two changes of reference torus in the formula for (2).

The conclusion gives an $F$-homomorphism $\pi:S\to B$ with
$\pi_K=d^{-1}\circ\xi\circ c$. On $K$-points it is onto with kernel
$\{a\beta(a)^{-1}:a\in S(K)\}$. In the diagram $S=T_0$ and $B=T^\flat$.
