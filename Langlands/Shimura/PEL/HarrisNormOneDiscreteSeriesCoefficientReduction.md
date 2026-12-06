# Analytic inputs for a normalized discrete-series coefficient

This module splits `HarrisNormOneDiscreteSeriesCoefficientStatement` into
six analytic statements about a normalized diagonal inverse matrix
coefficient of a discrete series on the Harris norm-one group
$G_1=\{|\nu|=1\}$. It proves that the six statements together imply
`HarrisNormOneDiscreteSeriesCoefficientStatement`, and so also the signed
ordinary regular orbital formula `HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement`.
It does not prove any of the six statements.

The route follows Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties* (Invent. Math. 108, 1992), proof of
Lemma 3.1, p. 659, which replaces a pseudo-coefficient by a normalized
matrix coefficient of the discrete series.

## Normalized inverse coefficients

`RealRepresentation.IsNormalizedInverseCoefficient P μ x d` says that $x$
is a unit $K_\infty$-finite vector, that $d>0$, that
$g\mapsto\langle x,P(g^{-1})x\rangle$ is smooth on $G_1$, and that for
all $y,z$ the function
$g\mapsto\overline{\langle x,P(g^{-1})y\rangle}\langle x,P(g^{-1})z\rangle$
is integrable on $G_1$ with
$$d\int_{G_1}\overline{\langle x,P(g^{-1})y\rangle}\,
\langle x,P(g^{-1})z\rangle\,d\mu(g)=\langle y,z\rangle .$$
For a discrete series, $d$ is then the formal degree for $\mu$
(Schur orthogonality). Each of the five coefficient statements below
assumes that $P_0$ is a discrete series with central character
$\chi^{-1}$ and that `P₀.IsNormalizedInverseCoefficient μ x d` holds, and
concerns
$$b(g)=d\,\langle x,P_0(g^{-1})x\rangle\qquad(g\in G_1).$$
Throughout, $\mu$ is any Haar measure on $G_1$.

## The six statements

1. `HarrisNormOneDiscreteSeriesRegularCharacterStatement`. Every discrete
   series with central character $\chi^{-1}$ has a regular character
   function (`RealRepresentation.IsRegularCharacterFunction`): a
   centrally covariant function, continuous on the regular semisimple
   locus, that represents the trace character on compactly supported
   smooth tests. This is Harish-Chandra's regularity theorem (Harish-Chandra,
   *Invariant eigendistributions on a semisimple Lie group*, Trans. AMS 119,
   1965, and *Discrete series II*, Acta Math. 116, 1966).
2. `HarrisNormOneCoefficientTemperedIntegrabilityStatement`. For every
   tempered $P$ with central character $\chi^{-1}$ and regular character
   function $\Theta$, the product $b\Theta$ is integrable on $G_1$. The
   coefficient of a $K_\infty$-finite vector of a discrete series lies in
   Harish-Chandra's Schwartz space, and tempered characters are tempered
   distributions given by locally integrable functions of controlled growth.
3. `HarrisNormOneCoefficientNonDiscreteVanishingStatement`. If such a $P$
   is not a discrete series and $b\Theta$ is integrable, then
   $\int_{G_1}b\Theta\,d\mu=0$. The input is this vanishing for each
   individual irreducible tempered $P$. The coefficient is a cusp form in
   Harish-Chandra's sense (Harish-Chandra 1966, *Discrete series II*). A
   tempered irreducible representation outside the discrete series is an
   irreducible summand of a representation unitarily induced from a proper
   parabolic subgroup (Knapp–Zuckerman, *Classification of irreducible
   tempered representations of semisimple groups*, Ann. of Math. 116,
   1982). The vanishing of the induced trace alone gives one equation for
   the sum over the summands. The constituent-level step uses operators:
   the integrated operator of the induced representation on $b$ depends
   only on the constant term of $b$ along that parabolic, so it is zero.
   Its restriction to each invariant irreducible summand is then zero, and
   so is the pairing of $b$ with the character of each summand.
4. `HarrisNormOneCoefficientNonEllipticVanishingStatement`. At every regular
   semisimple point $\gamma$ that is not elliptic, and for all supplied
   centralizer and quotient measures, the ordinary orbital integral of
   $b$ at `normalized σ γ` converges absolutely and vanishes. This is the
   Selberg principle for cusp forms (Harish-Chandra 1966, *Discrete series
   II*, Theorem 11, p. 78). Arthur (*The characters of discrete series as
   orbital integrals*, Invent. Math. 32, 1976, p. 205, (1)) states both the
   elliptic and the nonelliptic case of the orbital integrals of such
   coefficients, with absolute convergence.
5. `HarrisNormOneCoefficientEllipticConvergenceStatement`. On the regular
   elliptic part $V$ of $G_1$, the integrals
   $\int_{G_1}b(x^{-1}y^{-1}x)\,d\mu(x)$ converge absolutely for every
   $y\in V$, the integrals of the absolute values are bounded on compact
   subsets of $V$, and the signed integrals are continuous on $V$. For
   Schwartz functions these are Harish-Chandra's convergence and
   continuity results for orbital integrals on regular elements. The
   centralizers of regular elliptic points of $G_1$ are compact.
6. `HarrisNormOneCoefficientDensityStatement`. The coefficient satisfies
   `HarrisNormOneCoefficientOrbitalDensity`: on the family consisting of
   $b$ and the centrally covariant compact tests, regular orbital
   evaluation lies in the pointwise closure of the span of the regular
   tempered character pairings. For compactly supported tests alone, a
   density statement of this kind follows from Bouaziz (*Intégrales
   orbitales sur les groupes de Lie réductifs*, Ann. Sci. ÉNS 27, 1994,
   Corollary 3.3.2(c), p. 582). The coefficient $b$ is not compactly
   supported, so the statement goes beyond that case.

The connected-group sources do not cover the component of negative
multiplier, which occurs for signature $(1,1)$ at a single real place.
Each statement is stated for the full group $G_1$.

## The reduction

`harrisNormOneDiscreteSeriesCoefficientReduction` proves
`HarrisNormOneDiscreteSeriesCoefficientReductionStatement`, the implication
from the six statements to `HarrisNormOneDiscreteSeriesCoefficientStatement`.
Let $P_0$ be a discrete series with central character $\chi^{-1}$.

- `harrisNormOneSmoothFiniteVector` gives a unit $K_\infty$-finite vector $x$
  whose inverse coefficients are smooth on $G_1$.
  `harrisNormOneUnitVectorCoefficientNormalization` gives $d>0$ with the
  integrable normalized pairing. Together they give
  `P₀.IsNormalizedInverseCoefficient μ x d`.
- Statement 1 gives a regular character function $\Theta_0$ of $P_0$.
- Character pairing. Let $P$ be tempered with central character
  $\chi^{-1}$ and regular character function $\Theta$. Statement 2 gives
  integrability of $b\Theta$. If $P$ is a discrete series,
  `harrisNormOneDiscreteSeriesCharacterPairing` gives
  $\int b\Theta=1$ or $0$ according as $P$ is equivalent to $P_0$ or not.
  If $P$ is not a discrete series but is equivalent to $P_0$, then
  `IsEquivalent.hasTrace_iff` makes $\Theta$ a regular character function
  of $P_0$, and the same theorem applied to $P_0$ gives $1$. Otherwise
  statement 3 gives $0$.
- Density is statement 6.
- Orbital formula. At a regular semisimple elliptic point, statement 5 and
  the normalized pairing are the hypotheses of
  `harrisNormOneEllipticCharacterComparison`. That theorem gives
  integrability and the value $\Theta_0(\operatorname{normalized}(\gamma)^{-1})$
  divided by the centralizer mass. At a nonelliptic point, statement 4
  gives integrability and vanishing.

`harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs` proves
`HarrisRegularPseudoCoefficientOrdinaryOrbitalFromInputsStatement`. It
composes this reduction with `harrisRegularPseudoCoefficientOrdinaryOrbitalReduction`,
which derives `HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement` from
`HarrisNormOneDiscreteSeriesCoefficientStatement`.
