# Restricting the Weyl vector to the center

Kottwitz, *Sign changes in harmonic analysis on reductive groups* (1983),
pp. 291–292, uses the center of the simply connected covering group of the
adjoint group. The character defining map (3) on p. 292 is the restriction of
half the sum of the positive roots. This module isolates its construction on
geometric points in characteristic zero for a fixed choice of pinning.

Let $K$ be algebraically closed of characteristic zero and let $G$ be a simply
connected group over $K$ with a split pinning $p$. `IsRhoSign p χ` requires
that the coroots span the cocharacter lattice integrally. This allows the use
of `IntegralWeylVector.rho`, the integral character taking value one on the
simple coroots. For each point of the abstract center of $G(K)$ it requires a
preimage in the pinned torus on which this character evaluates to the image of
$\chi(z)\in\mathbb Z^\times$ in $K^\times$.

`RhoSignStatement` asserts existence and uniqueness of this homomorphism for
$p$, and says that the trivial homomorphism works if the root index is empty.
The sign values arise because twice the Weyl vector is the sum of the positive
roots, all trivial on the center. This assertion concerns one pinning over one
algebraically closed field. Comparison under changes of pinning or field is a
separate issue.
