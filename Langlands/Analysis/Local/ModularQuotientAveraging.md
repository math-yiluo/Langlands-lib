# Invariant integration of modular-equivariant functions

Let \(G\) be a second-countable locally compact Hausdorff group with
two-sided Haar measure \(\mu_G\), and let \(P\) be a locally compact
subgroup with left Haar measure \(\mu_P\). Use Borel σ-algebras. For
a measurable function \(\phi:G\to[0,\infty]\) satisfying
\(\phi(pg)=\Delta_P(p)\phi(g)\), choose a measurable nonnegative
weight \(\rho\) with
\(\int_P \rho(pg)\,d\mu_P^{\mathrm{inv}}(p)=1\) for every \(g\).
Here \(\Delta_P\) is the modular character that scales left Haar
under pushforward by right translation.
`modularQuotientAveraging` proves that
\(\int_G \rho(g)\phi(gk)\,d\mu_G(g)\) is independent of \(k\).

First compare two fiber-normalized weights. Insert the integral
of the second weight along the fiber, interchange integrals, and
change \(g\) by left translation. The equivariance introduces
\(\Delta_P(p^{-1})\). Inverting \(p\) and using the actual Haar
inversion density converts the remaining fiber integral to the
normalization of the first weight. Right translation of \(\phi\)
translates the weight in the reverse direction and therefore
preserves the normalized integral.

The construction provides the invariant functional that the compact
factor integration of Waldspurger, *La formule de Plancherel pour les
groupes p-adiques, d'après Harish-Chandra* (2003), §I.1, realizes on
modular-equivariant functions for a parabolic with a compact factor.
