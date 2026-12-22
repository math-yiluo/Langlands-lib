# Uniqueness of the coefficients on all lattice subsystems

`ExpansionUniquenessStatement` is the fixed-rank part of the uniqueness
argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.2, printed p. 280, using the identification of
classes on p. 279. It compares two systems of **linear maps**, with no
formula assumed for their weights. Haar measures and the test pairings
$r_J$ are the same on the two sides.

Fix a finite set $S$ of nonzero characters and a rank $n$. Index the
systems by the lattices $J$ in $\mathcal J(S,n)$ together with the full
character lattice, which gives the ambient system. For $J$ use the roots
$S\cap J$. The classes in this system are precisely the classes $K$ of
$S$ contained in $J$. Use their common spaces $U_K$ as computed in $S$.
Write $N_J$ for the annihilator of the tests $r_J$ on $D$.

Suppose two families $\rho_{J,K}:D\to U_K\otimes(D/N_J)$ have the
following properties.

* For $K<J$ in this system, $N_K\subseteq N_J$ and the projection of
  $\rho_{K,K}$ to the larger quotient kernel gives $\rho_{J,K}$.
* For each $J,\gamma,t$ the same function $f_J(\gamma,t)$ is equivalent
  to a representative of the germ
  $$
  z_J(\gamma,t)+\sum_{K\in\mathcal J(S\cap J,n)}
    (1\otimes r_J(t))\rho_{J,K}(\gamma).
  $$
  The lower Levi contribution $z$ is common to the two families, as in
  the induction on p. 280. Equivalence uses the domains for $S$ and a
  radius eventually bounded above by a positive multiple of the coordinate
  radius.

Then the two families agree on every indicated pair. This implication
uses the equality of the proper Levi contributions as an input. It does
not identify the relative Weyl groups or construct the test restrictions.
