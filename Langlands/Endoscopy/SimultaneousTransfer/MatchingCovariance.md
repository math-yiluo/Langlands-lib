# Independence and central covariance of matching rows

`matchingCovariance` proves [MatchingCovarianceStatement](MatchingRows.md).
Let $F$ be a nonarchimedean local field of characteristic zero. Fix the
norm and auxiliary data, transfer factors, compatible measures and
convergence hypotheses of that statement. Write $i$ for the inclusion of
the auxiliary torus $C$. If the regular auxiliary point $\epsilon$ is
geometrically conjugate to $i(c)\delta$ for $c\in C(F)$, then the matching
rows satisfy the equality of linear forms

$$
  \operatorname{row}_T(\epsilon)
    = \chi(c)^{-1}\operatorname{row}_R(\delta).
$$

Here $R$ and $T$ are arbitrary choices of finite transversals for the
rational conjugacy classes in each matching locus. Taking $c=1$ and
$\epsilon=\delta$ gives independence of these choices.

The identity follows from the factor law and the orbital normalization
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.1 p. 28 and I.2.4 pp. 34–35
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The formal statement takes [OrbitalCharacterStatement](Centralizer.md)
as an input. It assumes the factor law on the extension by zero and the
existence of the chosen transversals. Its conclusion concerns the source
linear forms and does not assert existence of a transfer.

## Pairing the representatives

Write $p^g$ for rational twisted conjugation and $\Delta_0$ for the
extension of the factor by zero. The original values are units, so
`NormData.extend_ne_zero_iff` identifies the matching locus at $\delta$
with the set of $p$ where $\Delta_0(\delta,p)\ne 0$. By `Factors.law`,

$$
 \Delta_0(\epsilon,p^g)
   =\chi(c)^{-1}\omega(g)\Delta_0(\delta,p).
$$

Taking $g=1$ gives equality of the two loci (`Factors.locus_eq`).

`Weighted.MatchingRepresentatives.sum_congr` compares sums over any two
finite transversals of the same locus. For each representative in $T$,
coverage by $R$ gives a conjugate representative in $R$. Two members of
$T$ with the same image are conjugate by symmetry and transitivity of
[twisted conjugacy](../Weighted/MatchingFibresCount.md), hence equal by
separation in $T$. Conversely each member of $R$ has a conjugate in $T$,
whose image must equal that member by separation in $R$. This gives the
bijection used by `Fintype.sum_bijective`, including for an empty locus.

## Comparing a pair of terms

Take $p\in R(\delta)$ and $q=p^g\in T(\epsilon)$. Write $Z_p,Z_q$ for
the full rational centralizers and $U,V$ for their respective neutral
centralizers on rational points. Source coherence supplies a bijection
$U\to V$ given by $a\mapsto g^{-1}ag$ that transports the Haar measures.

`componentIndex_conj` uses the inverse conjugation $b\mapsto gbg^{-1}$.
It identifies $Z_q$ with $Z_p$ since $q^b=q$ is equivalent to
$p^{gb}=p^g$, hence to $gbg^{-1}\in Z_p$ by
[`TwistedSpace.conj_eq_conj_iff`](OrbitProperCriterion.md). It also
carries $V$ onto $U$. Thus the coset relation $yx^{-1}\in V$ corresponds
to the coset relation in $U$. `Quotient.congr` gives a bijection
$V\backslash Z_q\simeq U\backslash Z_p$, proving equality of the indices
$m_q=m_p$ directly from their definition by cardinality.

`Source.index_normalized_conj` uses the same measure transport in the
orbital character law. The unnormalized integral acquires the multiplier
$\omega(g)^{-1}$. The [square root of the discriminant](StableCovariance.md)
is unchanged by `sqrtDiscriminant_conj`, so the normalized form satisfies
$I_q=\omega(g)^{-1} I_p$.

Finally `Finsupp.linearCombination_single` expands each row into the sum
of the forms with their individual coefficients. With $d$ denoting the
common `N.twistRoot`, each paired term satisfies

$$
  d\,\Delta_0(\epsilon,q)m_q^{-1} I_q
   = \chi(c)^{-1} d\,\Delta_0(\delta,p)m_p^{-1} I_p.
$$

The two factors of the source character cancel because $\omega(g)$ is a
unit. Reindexing the sum gives the result with the common auxiliary
character multiplier.
