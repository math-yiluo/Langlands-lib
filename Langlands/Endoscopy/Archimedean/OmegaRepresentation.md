# Hilbert space ω-representations and their traces

This module uses the conventions of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 427–428 and IV.1.6, p. 438. All names below are in `Langlands.Endoscopy.Archimedean`.

## Representations and tests

For a `TwistedSpace` $X$ under $G$ and a complex character $\omega$, an `OmegaRepresentation` consists of a continuous Hilbert representation $\pi$ of $G$ and bounded invertible operators $A(\gamma)$ satisfying
\[
 A(g\gamma g')=\omega(g')\pi(g)A(\gamma)\pi(g').
\]
`UnitaryCharacter` imposes continuity and modulus one on $\omega$. For a `RealReductiveGroup` structure on $G$, `OmegaRepresentation.AdmissibleFinite` imposes admissibility for its maximal compact subgroup and finite length of the Harish-Chandra module of $\pi$. `OmegaRepresentation.tests` consists of the functions $f$ on $X$ whose pullback $g\mapsto f(g\delta)$ belongs to `RealReductive.GlobalTestFunction` for every $\delta\in X$. Thus smoothness and compact support are tested in group charts.

For a chart origin $\delta$ and a group measure $\nu$, `OmegaRepresentation.HasTrace` means that there is a trace-class operator $T$ of trace $c$ such that for every vector $v$ the following integral exists and equals $Tv$.
\[
 \int_G f(g\delta)\pi(g)A(\delta)v\,d\nu(g).
\]
The definition uses `HasTwistedTraceOn` on the whole subgroup with the measure pulled back along the inclusion, as in `RealReductive.HasGlobalTrace`. For Haar measure this is the formula of IV.1.2 in the chart, since $\pi(g)A(\delta)=A(g\delta)$.

## Scalar modifications

A `Multiplier` consists of a continuous character $\chi$ on $G$ and a nowhere vanishing function $m$ on $X$ satisfying
\[
 m(g\gamma)=\chi(g)m(\gamma),\qquad
 m(\gamma g)\omega(g)=\omega'(g)m(\gamma)\chi(g).
\]
These are the identities used in `OmegaRepresentation.modify` to give the pair $(\chi\pi,mA)$ the covariance for $\omega'$. They cover two constructions in the source.

* In `Height.twist`, $\omega'=\omega$. A `Height` supplies the group and torsor heights in real orthonormal coordinates in $\mathbb C^n$. The group height is continuous and additive, and translation on either side adds it to the torsor height. Both multipliers are exponentials of the complex bilinear pairing $\sum_i z_i H_i$ with the respective heights. The module takes these heights as data.
* In `Multiplier.untwist`, $\chi=\mu$ satisfies $\mu(\operatorname{Ad}_\delta(g))\omega(g)=\mu(g)$. Setting $m(g\delta)=\mu(g)$ gives $\omega'=1$ as in the first case of IV.1.6.

## Trace identity

`OmegaTraceTwistStatement` states uniqueness of $c$ in the trace relation and two equivalences. The modified pair has trace $c$ on $f$ exactly when the original pair has trace $c$ on $mf$. Equivalently, the modified pair on $m^{-1}f$ and the original pair on $f$ have the same trace relation. This is the operator integral step of the change of character in IV.1.6. The formulation is derived from the displayed formulas by comparing the vector integrands. It works for any fixed chart and Borel group measure, with arbitrary functions and without admissibility or unitarity assumptions. It does not assert existence, chart independence, continuity, or descent to orbital integrals.
