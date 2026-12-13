# Square integrability from strict coinvariant bounds

`strictCoinvariantSquareIntegrability` proves
`StrictCoinvariantSquareIntegrabilityStatement` for an inner-type group with
$^{0}G=G$. The proof works directly on $^{0}G$ and does not need to rewrite
using this equality. It uses the given compatible Harish-Chandra actions and
works for the specified Borel structure and any Haar measure on $^{0}G$.

## Opposite chamber and sign

Irreducibility and unitarity give admissibility. Hence the Harish-Chandra
space consists of all $K$-finite vectors, and the module $X$ for the supplied
actions is irreducible and admissible. Choose a minimal pair $L$. By
`GKModule.hasStrictCoinvariants_iff`, each normalized ordinary coinvariant
exponent $\mu$ has positive real part on every nonzero vector in the closed
positive chamber of $L$. Its weight before normalization is
$\eta=\mu+\rho_L$.

Write $P=L^{\mathrm{opp}}$. For each pair of $K$-finite vectors use
`HilbertChamberFamily.nonempty_of_admissible` to expand the direct coefficient
$g\mapsto\langle x,\pi(g)y\rangle$ on the chamber of $P$. The coefficient
is finite under the enveloping center and under left and right compact
translations. `ParabolicPair.growthCriterion` therefore gives closed-chamber
bounds from the finite set of leading exponents.

Take a leading exponent $\nu$ and $H$ in this closed chamber with some
positive root strictly positive at $H$. Then $H\ne0$, and $-H$ is in the
original closed chamber since the positive roots change sign.
`HilbertChamberFamily.dominated_by_splitCoinvariantExponent` gives a normalized
ordinary exponent $\mu$ of $X$ for $L$ with
$$
\operatorname{Re}\nu(H)\le\operatorname{Re}\mu(H)
=-\operatorname{Re}\mu(-H)<0.
$$
In particular the real part of the unnormalized coefficient exponent
$\nu(H)-\rho_P(H)$ is at most $-\operatorname{Re}\eta(-H)$. This comparison
uses the original module on the opposite chamber, as in Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.2.5, printed pp. 79–80, and IV.3.2, p. 81.
For the negative weight convention see Wallach, *Real Reductive Groups I*
(1988), §4.3.5, printed p. 116.

## Strict margin and integration

The strict upper bound just proved is $(1-2/p)\rho_P(H)$ at $p=2$.
`CoefficientExpansion.memLp_of_strict_leadingExponents` applies since the
coefficient is continuous. Its estimate uses `exists_simpleRootSum_gap`.
When there are positive roots, the inequalities hold on every fundamental
ray, including rays on the walls. Finiteness of the leading set and of the
simple roots gives a single $\varepsilon>0$ with
$\operatorname{Re}\nu(H)\le-\varepsilon S(H)$, where $S$ sums the simple
roots. The growth estimate on the zero chamber now reads
$$
|f(k_1\exp(H)k_2)|\le C(1+\ell)^N
  \exp(-\rho_P(H)-\varepsilon S(H)),
$$
where $\ell$ is Cartan length. If there are no positive roots, the zero
chamber is reduced to zero, and compactness supplies a bound.

Since $S$ controls Cartan length on the zero chamber and
$e^{-\rho_P(H)}\le\Xi(\exp H)$, squaring gives a bound by a constant
times $\Xi^2(1+\ell)^{-r}$ for arbitrarily large $r$. Cartan decomposition
extends it over $^{0}G$. The Cartan shell estimates in
`xiSquareWeightIntegrable` give an integrable majorant. This implements the
passage from strict decay to integrability in Wallach, §§5.1.1–5.1.3, printed
pp. 138–139. Together with unitarity restricted to the subgroup, this proves
`IsDiscreteSeries`.
