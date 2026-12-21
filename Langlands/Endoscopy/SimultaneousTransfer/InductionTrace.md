# Induction traces on a parabolic chart

`ParabolicChart.InductionTraceStatement` states a distribution version of the
van Dijk formula. It treats ordinary and involutively twisted induction together.
This formulation arises from the compatibility with parabolic induction used
by B. Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit
Sp(N) and SO(N)*, Appendix A, pp. 946–948, in the derivation of (A.1).
The step considered here evaluates one induced trace. It makes no assertion
about transfer factors or the matching of tests.

The formulation is a generalization of the compact kernel calculation in
`Langlands.BaseChange.TwistedVanDijk.Proof`. Compare Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle*,
II.4.5, formula (2), p. 86, for the product induction and field automorphism
in `Langlands.BaseChange.TwistedVanDijkStatement`. The chart formulation here
is internal. It allows an arbitrary admissible inducing representation, an
involutive twist of the ambient group and a choice of coordinates for the
induced representation.

## Coordinates and measures

Let $G,M$ be second countable, Hausdorff, totally disconnected locally compact
groups with their Borel structures and left Haar measures $dg,dm$. Let $P$
be a `ParabolicChart` for the automorphism spaces of $\theta$ on $G$ and
$\tau$ on $M$, with $\theta^2=1$. The map of twisted spaces agrees with the
group inclusion $i$ of $M$. Write $U,K,du,dk$ for the subgroups and Haar
measures of the chart. `Iwasawa` specifies the pushforward of $dm\,du\,dk$
by $(m,u,k)\mapsto i(m)uk$ to be $dg$. Write $d(m)$ for the positive
square root `P.root m` of the chart modulus. Its multiplicativity is explicit.

For tests $f$ on $G$ and $\varphi$ on $M$, the hypothesis on $\varphi$ is
\[
 \varphi(m)=d(m)\int_{U\times K}
    f\big(k^{-1}i(m)\theta(u)\theta(k)\big)\,du\,dk.
\]
This is `P.constant 1 f`. In particular the unipotent variable occurs through
right translation in the twisted space, which accounts for $\theta(u)$.

## Representations and conclusion

Take admissible representations $\sigma$ on $V$ and $\pi$ on $W$, and
endomorphisms $A,T$ of $V,W$ respectively. An `InducedModel` identifies
$W$ by evaluation with the full space of functions $F:G\to V$ having an open
right stabilizer and satisfying
\[
 F(i(m)ug)=d(m)\sigma(m)F(g).
\]
Evaluation is injective and every such function occurs. The action of $G$
is by right translation, and the section corresponding to $Tw$ has value
$A(F_w(g))$ at $\theta(g)$. The covariance condition includes trivial action
of $U$ on the inducing space. In applying it to induction normalized by the
Haar modulus of a normalizer, one must check this condition on $U$ itself.

The claimed equality is
\[
 \operatorname{tr}(\pi(f)\circ T)=\operatorname{tr}(\sigma(\varphi)\circ A).
\]
These are the finite-rank traces of `BaseChange.twistedDistribution` for
$dg$ and $dm$. With identity automorphisms and identity endomorphisms this
is the ordinary induced character formula. This module only states the result.
