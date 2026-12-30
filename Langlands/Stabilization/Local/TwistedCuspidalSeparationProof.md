# Cuspidal separation on finite-dimensional subspaces

`twistedCuspidalSeparation` proves
[`TwistedCuspidalSeparationStatement`](TwistedCuspidalSeparation.md).
Write $Q=Y.\mathrm{tests}.Q$ for the stable compact quotient and
$i=O.\mathrm{ofCompact}$ for the inclusion from the compact quotient
of the [lower chart](TwistedStableChart.md) into its almost compact
quotient. The statement supplies the identification $e$ with $Q$ in the
coordinates of the bottom central average. The proof uses its linear
inverse. With $j=i\circ e^{-1}$ and the spectral parameter at the trivial
twist, the identities `hj` and `hχ` give
$$
 j(e x)=i x,\qquad \chi_\rho(e x)=\mathrm{tr}_\rho(i x)(0).
$$
Call $y\in Q$ cuspidal if $c_r(jy)=0$ for each specified constant term
$c_r$. Separation says that for a cuspidal $e x$, vanishing of all
$\chi_\rho(e x)$ implies $i x=0$.

## Spanning the restricted dual

Let $W$ be a finite-dimensional complex vector space and let $S$ be
the span in $W^*$ of a family of forms $g_r$. In `full_dual`,
`Submodule.coe_dualCoannihilator_span` identifies the coannihilator
$S_\perp$ with the common kernel of the $g_r$. Finite-dimensional duality
gives $S=(S_\perp)^\perp$, so $S=W^*$ exactly when $S_\perp=0$.

Assume separation and take a finite-dimensional subspace $W\subseteq Q$
of cuspidal classes. If $y\in W$ lies in the common kernel of the
restrictions $\chi_\rho|_W$, apply separation to $e^{-1}y$ to get $jy=0$.
By [`OrbitalChart.ofCompact_injective`](OrbitalExtensionProof.md),
$i$ is injective, since cutting at the height of an orbit preserves its
orbital evaluation. Thus $y=0$ and `full_dual` gives spanning on $W$.

Conversely, given a cuspidal $e x$ killed by every $\chi_\rho$, take
$W=\operatorname{span}\{e x\}$. Each $c_r\circ j$ kills this entire
subspace by linearity. It is finite-dimensional even when $e x=0$.
Spanning on $W$ and `full_dual` give $e x=0$, hence $i x=j(e x)=0$.
This argument requires no finite-dimensionality of $Q$.

## From orbital detection to separation

Fix $y=e x$ as in the converse. The kernel of evaluation at $y$ in $Q^*$
contains all $\chi_\rho$ and each form $u\circ c_r\circ j$ in
`fromConstantTerms`, since $u(c_r(jy))=u(0)=0$. It therefore contains
their span. The assumed reduction by induction for $V$ is precisely the
inclusion of $V$ in that span. Every member of $V$ vanishes at $y$, so
orbital detection makes all regular orbital evaluations of $y$ vanish.
By [`orbitalQuotient`](../../Endoscopy/SimultaneousTransferQuotient.md)
these evaluations separate classes in $Q$. Thus $y=0$ and $i x=0$.

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2 (2016), VIII.4.2, p. 973 uses stable elliptic tests on a cuspidal
class. XI.5.2(i), p. 1284 gives detection by all stable tempered traces
for a quasi-split group with inner twist and trivial character. Applying
the argument in these coordinates requires both detection and the
reduction of those traces to the elliptic tests and forms through proper
constant terms. The theorem keeps both as explicit hypotheses.
