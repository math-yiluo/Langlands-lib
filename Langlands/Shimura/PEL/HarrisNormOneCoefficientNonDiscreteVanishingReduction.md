# Vanishing of discrete-series coefficient pairings outside the discrete series

This module reduces `HarrisNormOneCoefficientNonDiscreteVanishingStatement`
(from `HarrisNormOneDiscreteSeriesCoefficientReduction`) to two statements
about matrix coefficients on the Harris norm-one group
$G_1=\{|\nu|=1\}$. It proves the implication
`harrisNormOneCoefficientNonDiscreteVanishingReduction` and a transport
lemma for the discrete series. It does not prove either of the two input
statements.

Throughout, $\mu$ is any Haar measure on $G_1$, $\chi$ a character of the
centre of $G$, and "compact-finite" means $K_\infty$-finite. Inner products
are linear in the second variable.

## Transport of the discrete series

`RealRepresentation.IsEquivalent.isDiscreteSeries`: if $P$ is a discrete
series with a central character and $Q$ is equivalent to $P$ and unitary
on $G_1$, then $Q$ is a discrete series.

The proof: let $e:P\to Q$ be the equivalence. Because both actions are
unitary on $G_1$, the adjoint $e^*$ intertwines $Q$ with $P$ on $G_1$, so
$e^*e$ commutes with the irreducible unitary action of $G_1$ on $P$
(`RealRepresentation.isTopologicallyIrreducible_normOne`) and is a scalar
$c$ by Schur's lemma (`exists_eq_scalar_of_unitary_commute`). For
compact-finite $x,y\in Q$ the vectors $e^{-1}x,e^{-1}y$ are compact-finite
in $P$, since $e^{-1}$ intertwines the actions of $K_\infty$
(`Langlands.FiniteVectors.IsFiniteVector.map`), and
$$\langle x,Q(g)y\rangle=\langle e^*x,P(g)e^{-1}y\rangle
=\bar c\,\langle e^{-1}x,P(g)e^{-1}y\rangle\qquad(g\in G_1),$$
which is square integrable.

## The two input statements

1. `HarrisNormOneDiscreteSeriesSubquadraticCoefficientStatement`. Every
   discrete series $P$ with a central character $\chi$ has an exponent
   $1<q<2$ such that every compact-finite matrix coefficient
   $g\mapsto\langle x,P(g)y\rangle$ on $G_1$ is in $L^q(\mu)$
   (`RealRepresentation.HasLpCoefficients P μ (ENNReal.ofReal q)`).

   Source: Wallach, *Real Reductive Groups I* (1988). Theorem 5.5.4
   (printed p. 154) shows that the Harish-Chandra module of an irreducible
   square-integrable representation is rapidly decreasing: its leading
   exponent $\Lambda$ satisfies $\Lambda+\rho\in-{}^+(\mathfrak a^*)$
   (definition in 5.1.1, printed p. 138). By Theorem 4.3.5 and the proof of
   Proposition 5.1.2 (printed p. 138), compact-finite coefficients satisfy
   $|\langle \pi(k_1ak_2)v,w\rangle|\le C(1+\log\|a\|)^d a^{\Lambda}$ on
   $K\,\mathrm{Cl}(A^+)K$. With the Cartan decomposition of Haar measure,
   whose density on $\mathrm{Cl}(A^+)$ is at most a constant times
   $a^{2\rho}$, this bound puts the coefficients in $L^q$ for every
   $q<2$ close enough to $2$ that $2\rho+q\Lambda$ is negative on
   $\mathrm{Cl}(\mathfrak a^+)\setminus\{0\}$.

2. `HarrisNormOneTemperedCoefficientOrthogonalityStatement`. Let $P$ be a
   discrete series with central character $\chi$ whose compact-finite
   coefficients are in $L^q(\mu)$ for some $1<q<2$, and let $Q$ be a
   tempered representation (`RealRepresentation.IsTempered`) with the same
   central character, not equivalent to $P$. Then for compact-finite
   $v\in P$ and $x\in Q$ the function
   $$f(g)=\langle v,P(g^{-1})v\rangle\,\langle x,Q(g)x\rangle\qquad(g\in G_1)$$
   is integrable on $G_1$ and $\int_{G_1}f\,d\mu=0$.

   Origin: this is the extension, from inequivalent discrete series to
   inequivalent tempered representations, of the orthogonality that
   `HarrisNormOneDiscreteSeriesOrthogonalityStatement` states for discrete
   series. Integrability follows from Hölder's inequality, since
   $\langle v,P(g^{-1})v\rangle=\overline{\langle v,P(g)v\rangle}$ is in
   $L^q$ and temperedness puts $\langle x,Q(g)x\rangle$ in $L^{q'}$ for the
   dual exponent $q'=q/(q-1)>2$. The vanishing is Harish-Chandra's: the
   absolutely convergent pairing of coefficients of $P$ against
   coefficients of $Q$ is a $G_1$-invariant bounded form, hence defines an
   intertwining map of Harish-Chandra modules, which is zero when $Q$ and
   $P$ are inequivalent (by `RealRepresentation.isEquivalent_iff_on_normOne`,
   equivalence on $G_1$ and on $G$ agree for equal central characters).

`HarrisNormOneCoefficientNonDiscreteVanishingReductionStatement` is the
implication from these two statements to
`HarrisNormOneCoefficientNonDiscreteVanishingStatement`.

## The proof of the reduction

Let $P_0$ be a discrete series with central character $\chi^{-1}$,
$b(g)=d\langle x,P_0(g^{-1})x\rangle$ its normalized inverse coefficient
(`RealRepresentation.IsNormalizedInverseCoefficient`), and $P$ a tempered
representation with central character $\chi^{-1}$ that is not a discrete
series, with regular character function $\Theta$ such that $b\Theta$ is
integrable on $G_1$.

1. The first input gives $1<q<2$ with the coefficients of $P_0$ in $L^q$.
2. $P$ is not equivalent to $P_0$: otherwise
   `RealRepresentation.IsEquivalent.isDiscreteSeries`, applied to the
   equivalence $P_0\simeq P$ and the unitarity of $P$ on $G_1$, would make
   $P$ a discrete series.
3. The second input, for $P_0$ and $Q=P$, shows that for every
   compact-finite $y\in P$ the product $b(g)\langle y,P(g)y\rangle$ is
   integrable with zero integral.
4. As in the inequivalent case of `harrisNormOneDiscreteSeriesCharacterPairing`,
   $b$ is continuous, left compact-finite
   (`RealRepresentation.isLeftCompactFinite_inverseCoefficient`), smooth on
   $G_1$ and centrally covariant with character $\chi$ on the positive
   scalars, so `harrisNormOneLeftFiniteCharacterPairing` writes
   $\int_{G_1}b\,\Theta\,d\mu$ as a finite sum
   $\sum_i\int_{G_1}b(g)\langle e_i,P(g)e_i\rangle\,d\mu(g)$ over an
   orthonormal basis of a finite-dimensional space of compact-finite
   vectors. Each term vanishes by step 3.
