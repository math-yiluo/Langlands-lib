# Conjugation between twisted Levi spaces

The action in MW IV.1.4, p. 433 moves between Levi summands. For this purpose `NormalizerLift.Carries` records the ambient group element used in a comparison of lifts. The two twisted spaces may be different. Their groups are subgroups $H,K$ of $G$, and the lifts have inducing subgroups $M\subset H$, $M'\subset K$. Write $\iota,\kappa$ for the two maps to the ambient twisted space.

For fixed $g\in G$, the relation requires conjugation by $g$ to identify $M$ with $M'$ and a unitary $U$ to intertwine the corresponding representations under this identification. There must be a correction $m\in M'$ such that
\[
  \kappa(\gamma')g=mg\iota(\gamma),\qquad
  A'U=\omega(g^{-1})\sigma'(m)UA.
\]
The scalar is the right multiplier in the normalizer action of Waldspurger, *La formule des traces locale tordue*, §§2.8–2.9, pp. 40–41. This uses the same convention as `NormalizerLift.Conjugate`. See the [note on the printed conjugation formula](../../../notes/errata/waldspurger-2012-formule-traces-locale-tordue.md).

`AmbientLiftStatement` gives composition, reversal and simultaneous circle rotation for these comparisons. The three implications only use the maps on points. Conditions on how $g$ transports $H$ to $K$ and on whether all representatives can be transported are separate. For a single map respecting both translations, existence of a comparison by some $h\in H$ is equivalent to conjugacy within the twisted space of $H$ itself. This last equivalence uses the injectivity forced by left equivariance.
