# Unitary lifts and essentiality

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, uses elliptic triples with a circle action. For the distinction between a lift and its image modulo the circle, see Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §§2.8–2.9. By §2.11 ellipticity requires $W_0^G(\sigma)=1$, so the lifted R-element in this case is already the class of a unitary normalizer pair modulo left translation by $M$.

## Representatives

`Langlands.Endoscopy.Archimedean.NormalizerLift` packages a subgroup $M$ of $G$, a continuous Hilbert representation $\sigma$ of $M$, a point $\gamma$ of the twisted space normalizing $M$, and a unitary operator $A$ with
\[
 \sigma(\operatorname{Ad}_\gamma x) A=\omega(x) A\sigma(x)\qquad (x\in M).
\]
This is the normalizer formula of §2.8. The data here are general enough to study conjugacy before imposing that $M$ be a semi-standard Levi, $\sigma$ be of the discrete series, or the Weyl element be regular. `phase z` replaces $A$ by $zA$ for $|z|=1$.

## Conjugacy of lifts

`Conjugate` compares two such representatives $(M,\sigma,\gamma,A)$ and $(M',\sigma',\gamma',A')$. A witness consists of $g\in G$, the isomorphism $e\colon M\to M'$ given by conjugation by $g$, a unitary $U$ intertwining $\sigma$ with $\sigma'\circ e$, and $m\in M'$ such that
\[
 \gamma' g = mg\gamma,\qquad A'U=\omega(g^{-1})\sigma'(m)UA.
\]
The character factor here follows the two normalizer actions of §2.8, p. 40. The right multiplier in conjugation is $g^{-1}$, so the right action contributes $\omega(g^{-1})$. The transport formula printed on p. 41 uses $\omega(g)$ instead. These agree for quadratic characters. For general unitary characters, the left and right actions and the definition by R-conjugacy of §2.9 give the inverse factor. Indeed, if $g=a\in M$, put $b=\operatorname{Ad}_\gamma a$ and $m=ba^{-1}$. Then $ma\gamma=\gamma a$ and
\[
 A\sigma(a)=\omega(a^{-1})\sigma(b)A
  =\omega(a^{-1})\sigma(m)\sigma(a)A.
\]
These are the identities in `InnerTranslate`. Using $\omega(a)$ in the last expression would multiply the original operator by $\omega(a)^2$ even for an inner change of representative. The convention here keeps the right covariance of MW IV.1.2, p. 427. The extra $m$ allows the entire left $M'$-orbit of the resulting pair. Taking $g=1$ and $U$ the identity includes a change of representative within the original left orbit. `Essential` requires that a phase change conjugate to the original lift have phase one. This is the condition from §2.9 expressed on representatives for the trivial reflection subgroup case.

`LiftConjugacyStatement` includes `InnerTranslate` and states that this relation is an equivalence, simultaneous phase change preserves and reflects it, and essentiality is unchanged by conjugation or phase. For conjugate representatives with the first essential, conjugacy after separate phase changes forces the two phases to agree. These conclusions are derived from the representative formulas and apply even without irreducibility or a choice of inducing parabolic.
