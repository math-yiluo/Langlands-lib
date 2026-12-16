# Division at a finite level of a p-divisible group

Let $G$ and $H$ be $p$-divisible groups over a perfect field $k$ of
characteristic $p$. For a morphism $f:G\to H$, `LevelDivisionStatement`
asserts that if $f_n:G[p^n]\to H[p^n]$ is the zero group scheme map,
then $f=p^n g$ for some morphism $g:G\to H$ of the same towers. The scalar
is the natural number $p^n$ acting by repeated addition. At $n=0$ one can
take $g=f$.

This is a consequence of the contravariant Dieudonné correspondence.
By `FiniteDieudonneRealization.ev_pull` and `DieudonneSystem.ev_eq_zero_iff`,
vanishing at level $n$ puts the image of $M(f):M(H)\to M(G)$ inside
$p^n M(G)$. Torsion freeness makes pointwise division unique, so the
quotient respects the Witt scalars and both operators. The additive
correspondence `FiniteDieudonneRealization.homEquiv` then gives the
required morphism of towers.
