# Integral induction duality in rational Levi coordinates

The module `Langlands.Representation.Aubert.Connected.InductionDual` works in
`Langlands.Aubert.General.RationalPointFamily.Connected`. Let $G$ be connected
reductive over a nonarchimedean local field, $K$ a subset of the simple roots,
and $\zeta$ any standard cocharacter for $K$. Write $P$ for the standard parabolic
and $Q$ for the opposite defined by $\zeta$. For either choice $S=P,Q$ write $I_S$
for normalized induction from the rational points of the standard Levi scheme,
and $D$ for smooth contragredience on the relevant group. The two maps
`standardInductionDual` and `oppositeInductionDual` have type

$$I_S^{\mathrm{op}}\mathbin{\cdot}D_G \simeq D_M\mathbin{\cdot} I_S,$$

with composition written in execution order. They are natural on all smooth
complex representations in the indicated universe $\max(u+1,v)$.

## Choice of maps

The source of the normalization is D. Renard, *Représentations des groupes
réductifs p-adiques*, 9 July 2026, III.2.7, printed p. 78 (PDF p. 84,
`renard-2026-representations-groupes-reductifs-padiques`). The coefficient
pairing there uses the relative modular twist on compact induction. Compactness
of the parabolic quotient and the two half characters in normalized induction
give the version implemented by `exists_isNaturalIntegralDuality_of_compactSpace`.
The module makes internal choices of this comparison and transports them to
the Levi scheme.

On the literal Levi subgroup write $i_S$ for normalized induction. The maps
$C_S$ named `standardDual` and `oppositeDual` come with `standardDual_integral`
and `oppositeDual_integral`. For each $S$ a single measure $m_S$ on the top
subgroup of $G(k)$ represents the pairing for every smooth inducing object $A$,
functional $\ell\in D_G(i_S A)$ and section $f\in i_S A$ by

$$\langle\ell,f\rangle=\int\langle(C_{S,A}\ell)(g),f(g)\rangle\,dm_S(g).$$

The measures are chosen separately. There is no assertion about the relative
scaling of their restrictions to the two open cells.

For $P$ use `standardIntegralDuality`. For $Q$, `oppositeIntegralDuality` uses
`rationalOppositeCell_hypotheses` for continuity of the Levi projection and
compactness of the quotient. Closedness follows from the inverse cocharacter.
Unimodularity of the Levi and opposite radical identifies the modular character
of $Q$ with the restricted Haar modulus on its radical. Together with
unimodularity of $G(k)$ these facts give the compact quotient theorem above.

Finally let $b$ be `leviRationalPointHomeomorph` and $T$ pullback along $b^{-1}$.
Then $I_S A=i_S(T A)$. The general construction `inductionDualInChart` first
applies $C_{S,T A}$, then applies $i_S$ to the identification $D(T A)\simeq T(D A)$
that retains each functional. `inductionDualInChart_hom_app` proves this formula
by simplifying the associators and the two whiskerings.
