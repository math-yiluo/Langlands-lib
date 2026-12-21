# Nilpotent orbital distributions for split groups of types B and C

`Langlands.Endoscopy.SplitBC.SplitNilConvergenceStatement` concerns the split symplectic group $\mathrm{Sp}_{2n}$ or split odd special orthogonal group $\mathrm{SO}_{2n+1}$ over a $p$-adic field of universe level zero, with its specified topological data. Let $G$ be the group of field points and $Y$ the matrix Lie algebra, with action by conjugation. Equip $G$ with a Borel measurable structure and a two-sided Haar measure $dg$.

For each $x\in Y$ nilpotent as a matrix, there exists a distribution $D$ satisfying `Generic.QuotientOrbital dg x D`. In detail, for $H=G_x$ there are Borel measurable structures on $H$ and $H\backslash G$, with multiplication measurable on $H$, a two-sided Haar measure $dh$ on $H$, and a quotient measure $\nu$ compatible with $dg,dh$. For every Schwartz–Bruhat test $f$ on $Y$ the integrand below is integrable and
$$
D(f)=\int_{H\backslash G} f(g^{-1}xg)\,d\nu(Hg).
$$
The choice of $dh$ is existential. No canonical normalization of the nilpotent orbital integrals is asserted.

This is a derived local ingredient for including the lower nilpotent terms alongside the regular terms in the character expansions used for [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3).
