# Tempered characters determine the orbital integrals of a coefficient plus tests

This module states `HarrisNormOneCoefficientOrbitalVanishingStatement` and
does not prove it. It is the form, for the Harris norm-one group
$G_1=\{|\nu|=1\}$, of the theorem that a Harish-Chandra Schwartz function
whose tempered characters all vanish has vanishing regular orbital integrals
(Arthur, *Harmonic analysis of invariant distributions*, 1978, Corollary of
Theorem 2, printed p. 388).

## The statement

Fix a central character $\chi$ of $G$, a Haar measure $\mu$ on $G_1$, a
discrete series $P_0$ with central character $\chi^{-1}$, and a unit
$K_\infty$-finite vector $x$ with formal degree $d$, in the sense of
`RealRepresentation.IsNormalizedInverseCoefficient P₀ μ x d`. Put
$$b(g)=d\,\langle x,P_0(g^{-1})x\rangle\qquad(g\in G_1),$$
the normalized inverse coefficient used in
`HarrisNormOneCoefficientDensityStatement`. Take a complex number $t$ and a
finitely supported family $a=(a_f)$ of complex numbers indexed by the
`TestFunction σ χ` that are centrally covariant (`IsCentrallyCovariant D f`),
and consider the combination
$$\varphi=t\,b+\sum_f a_f\,f|_{G_1}.$$

Hypothesis. For every tempered representation $P$ of $G$
(`RealRepresentation.IsTempered`) with central character $\chi^{-1}$ and every
regular character function $\Theta$ of $P$
(`RealRepresentation.IsRegularCharacterFunction`),
$$t\int_{G_1}b\,\Theta\,d\mu+\sum_f a_f\int_{G_1}f\,\Theta\,d\mu=0 .$$

Conclusion. For every regular semisimple $\gamma\in G$ (`IsRegularSemisimple D C γ`),
every $c$ and all centralizer and quotient measures
`O : OrbitalMeasures D C μ γ c`,
$$t\,O_\gamma(b)+\sum_f a_f\,O_\gamma(f|_{G_1})=0,$$
where $O_\gamma(h)$ is `orbitalIntegral (normalized σ γ) O.quotient h`, the
orbital integral on $G_1$ at the point `normalized σ γ` of $G_1$ obtained by
scaling $\gamma$ with a positive real scalar.

The integrals stay separate on both sides: the statement pairs each function
with each character and takes each orbital integral on its own, and combines
the resulting numbers linearly. It says nothing about the convergence of these
integrals; in Lean a divergent Bochner integral is $0$.

Mathematically the statement is equivalent to
`HarrisNormOneCoefficientDensityStatement`: in $\mathbb C^I$ with the product
topology, a vector lies in the closure of a subspace exactly when every
finitely supported coefficient vector that annihilates the subspace
annihilates it (one direction by finite-dimensional duality on finitely many
coordinates, the other because pairing with a finitely supported vector is
continuous). `HarrisNormOneCoefficientDensityReductionStatement` states only
the direction from this statement to the density statement.

## Mathematical origin

The statement is Arthur's corollary applied to $\varphi$ on $G_1$, with the
regular orbital integral at `normalized σ γ` as the invariant tempered
distribution.

- Arthur (1978, printed p. 384) works with $G$ the real points of a reductive
  algebraic group over $\mathbb R$, Harish-Chandra's Schwartz space
  $\mathcal C(G)$ and tempered invariant distributions. In the Example on the
  same page, the orbital integral at a regular point of a Cartan subgroup is a
  tempered invariant distribution (Harish-Chandra). The Corollary of
  Theorem 2 (printed p. 388) says that for $f\in\mathcal C(G)$, if the
  character of every irreducible tempered representation vanishes on $f$,
  then $I(f)=0$ for every invariant tempered distribution $I$.
- The function $\varphi$ lies in $\mathcal C(G_1)$. The tests $f$ are smooth
  with compact support on $G_1$. The coefficient $b$ is a $K_\infty$-finite
  and $\mathfrak z$-finite square-integrable function; for such eigenfunctions
  Harish-Chandra proved that square integrability is equivalent to lying in
  $\mathcal C(G)$ (*Discrete series for semisimple Lie groups II*, Acta Math.
  116, 1966, Introduction, printed p. 4, and Lemma 43, printed p. 55).
- Each tempered character, paired with a Schwartz function, is given by the
  integral against its character function, and each regular orbital integral
  of a Schwartz function converges absolutely, so both sides split into the
  separate integrals of the statement.
- The hypothesis quantifies only over representations of $G$ with central
  character $\chi^{-1}$. Every point of $G$ is a positive real scalar times a
  point of $G_1$, in a unique way, so an irreducible tempered representation
  of $G_1$ extends to $G$ with any prescribed character on the positive
  scalars. Since $\varphi(zg)=\chi(z)\varphi(g)$ for central $z$, the pairing
  of $\varphi$ with a character whose central character on the centre
  of $G_1$ differs from $\chi^{-1}$ vanishes. So the hypothesis is Arthur's
  condition (a) for $\varphi$.

Bouaziz (*Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci.
ÉNS 27, 1994, Corollary 3.3.2(c), printed p. 582) gives the weak density of
the span of tempered characters among invariant distributions for groups of
Harish-Chandra's class (§1.2, printed p. 576); this covers compactly supported
tests but not the coefficient $b$, which is not compactly supported.

The sources treat real points of connected reductive groups. $G_1$ is the
group of real points of the kernel of $\nu^2$, which is disconnected as an
algebraic group when $G_1$ contains elements of multiplier $-1$; for that
component the statement goes beyond the cited sources. The statement is
made for the full group $G_1$, as is `HarrisNormOneCoefficientDensityStatement`.
