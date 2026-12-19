# Closedness of rational points of semisimple geometric twisted classes

This module proves `geometricClassClosed : GeometricClassClosedStatement`, the
statement of [GeometricClass](GeometricClass.md): let $F$ be a nonarchimedean
local field of characteristic zero, $G$ an affine connected reductive group over
$F$, locally of finite type, $\theta$ an automorphism of $G$ some positive power
of whose base change to $\bar F$ is inner (`FiniteGeometricOuterOrder θ`), and
$p\in G(F)$ twisted semisimple (`TwistedSemisimple θ p`: the base change of
$\operatorname{Int}(p)\circ\theta$ preserves a Borel pair of $G_{\bar F}$). Then
the set `geometricClass θ p` of $y\in G(F)$ whose image in $G(\bar F)$ equals
$g^{-1}p\,\theta(g)$ for some $g\in G(\bar F)$ is closed in $G(F)$ for its
topology induced from $F$.

## Proof

The theorem is the composite of two Library results.

1. `twistedClassZariskiClosed : TwistedClassZariskiClosedStatement`
   ([TwistedClassZariskiClosed](TwistedClassZariskiClosed.md)). Over an
   algebraically closed field $k$ of characteristic zero, for $G$, $\theta$ as
   above (with $\theta^n=\operatorname{Int}(t)$ for some $n>0$, $t\in G(k)$) and
   $p\in G(k)$ such that $\operatorname{Int}(p)\circ\theta$ preserves a Borel
   pair, there is a closed subset $Z$ of the underlying space of $G$ whose
   $k$-points are exactly the twisted class $\{g^{-1}p\,\theta(g)\}$. Its proof
   writes the twisted class as the $G(k)$-saturation of a closed $B$-stable set
   for a Borel subgroup $B$, and uses properness of $G/B$.
2. `geometricClassClosed_of_twistedClassZariskiClosed`
   ([GeometricClassClosedReduction](GeometricClassClosedReduction.md)) derives
   `GeometricClassClosedStatement` from `TwistedClassZariskiClosedStatement`:
   apply the latter to the base change $G_{\bar F}$, $\theta_{\bar F}$ and the
   extension $\bar p$ of $p$, push the closed set $Z$ forward along the integral
   (hence closed) projection $G_{\bar F}\to G$, identify `geometricClass θ p`
   with the $F$-points of $G$ whose underlying point lies in that image (the
   fibre of the projection over a rational point is a single point), and use
   that this condition cuts out a closed subset of $G(F)$, by continuity of
   evaluation of regular functions on $G(F)$.

The Lean proof is the single application
`geometricClassClosed_of_twistedClassZariskiClosed twistedClassZariskiClosed`.
