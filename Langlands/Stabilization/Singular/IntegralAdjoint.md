# Integral levels and adjoint lifts

`IntegralAdjointStatement` gives a criterion for the automorphism used on p. 389 in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Proposition 7.5, to preserve the integral subgroup and fix torus points. It uses a central adjustment over the geometric field. This is a derived argument applicable to the integral root coordinates in `SingularDetectionStatement`.

Let $R$ be an integrally closed domain with fraction field $F$ of characteristic zero. Let $B$ be the integral closure of $R$ in $K=\overline F$, with compatible algebra structures and fraction field $K$. Let $G$ be connected reductive over $F$ and $M$ an integral model over $R$. Supply a closed embedding of a split torus with finite coordinate set $N$ in the base change of the model to $B$. Take an abelian group $X$ with a $\mathbb Z$-basis indexed by $N$ and a subgroup $Q\subseteq X$. The geometric homomorphism
$$
\mathrm{pin}\colon \operatorname{Hom}(X,K^\times)\longrightarrow G(K)
$$
is required to be the generic point map of this embedding in those basis coordinates. Assume that all characters trivial on $Q$ have central image. In the application $Q$ is the root lattice.

Let $p$ take values in $B^\times$ on $Q$, and suppose $t=\mathrm{pin}(p)$ has central Galois discrepancies $t^{-1}\sigma(t)$. Then a central $z\in G(K)$ exists such that $tz$ is integral for the model over $B$. Moreover an $F$-automorphism of $G$ acts by conjugation by $t$ on geometric points, preserves $M(R)$ in both directions, and fixes every rational point lying geometrically in the image of `pin`. No rationality assumption on the central adjustment is required.
