# The finite Weyl numerator of a compact type

Let $G$ be connected and real reductive with maximal compact subgroup $K$.
Fix a compact Cartan subalgebra $\mathfrak t$ and a positive system $P$.
Write $C$ for its compact positive roots and $\rho_C$ for their half sum.
Take a nonzero finite-dimensional complex representation $\sigma$ of $K$
with no proper nonzero invariant subspace. `IsKTypeDifferential` requires
continuity of its matrix coefficients and identifies their derivatives along
curves at the identity with the supplied complexified differential $\delta$.

`CompactKTypeWeylNumeratorStatement` asserts that for every $X\in\mathfrak t$
and $k\in K$ with $k=\exp X$,

$$
\operatorname{tr}\sigma(k)\prod_{\alpha\in C}(1-e^{-\alpha(X)})
  =\sum_\nu c(\nu)e^{\nu(X)}.
$$

One finitely supported function $c$ on the real-linear complex-valued forms
works for all $X$, including singular points. It vanishes off the differentials
of continuous Cartan characters. On dominant analytically integral forms
$\nu$ it is the complex dimension of the $\nu$-weight space **killed by all
positive compact root spaces**, computed using $\delta$. For every simple
root $\alpha$ of $C$ and every analytically integral $\nu$ it satisfies
$c(s_\alpha(\nu+\rho_C)-\rho_C)=-c(\nu)$.

## Derivation from the character formula

See N. R. Wallach, *Real Reductive Groups I* (1988), §1.7.5, pp. 38–39,
and §§2.5.2–2.5.4, pp. 65–67, especially the theorem on p. 67. The compact
group in that theorem is $K$ here, connected by Cartan decomposition.
The torus has Lie algebra $\mathfrak t$. A positive Hermitian form can be
averaged over $K$, so the unitary convention there costs no hypothesis.
For highest weight $\lambda$, Wallach's identity is
$A(\rho_C)\chi_\lambda=A(\lambda+\rho_C)$. Pull it back along the
exponential and multiply by $e^{-\rho_C(X)}$. This cancels the leading
exponential in the denominator of §2.5.2. The exponents on the right are
$w(\lambda+\rho_C)-\rho_C$ with coefficients $\det w$. They are integral
since $w\rho_C-\rho_C$ is a sum of signed roots. The formula thus descends
from the cover used in §2.5.3 even if $\rho_C$ itself does not descend.
Left multiplication by a simple reflection reverses the sign. Since
$\lambda+\rho_C$ is strictly dominant, only $\lambda$ contributes in the
dominant chamber, with coefficient one, in agreement with the highest
weight line of the irreducible module. This is the finite character step
used in §8.7.2, p. 324, between (4) and (5), before integration.

Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
