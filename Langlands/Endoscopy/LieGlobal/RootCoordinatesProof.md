# Proof of simple-root coverage

`rootCoordinates` proves `RootCoordinatesStatement`. The construction
uses the direct sum decomposition `isInternal_weightSpace_of_isSplitTorus`.
Collect bases of all the weight spaces and reindex the resulting finite
basis by \(\operatorname{Fin}(n)\).

Each nonzero weight is a relative root because its basis vector is nonzero.
Genericity gives the sign, and `relativeRootNegation` supplies the opposite
root in the negative case. Induction on positive roots adds the coefficient
tuples for sums of roots and uses a single unit coefficient for a simple
root. The zero character gets the zero tuple.

Fix \(\alpha\) and suppose there is no coordinate with the three stated
properties. For any standard cocharacter \(\zeta\) for
\(\Delta\setminus\{\alpha\}\) the pairing is

\[
  \left\langle\sum_\beta d(\beta)\beta,\zeta\right\rangle
    = d(\alpha)\langle\alpha,\zeta\rangle .
\]

The last factor is positive. On each nonzero coordinate of \(X\), a weight
written as a positive sum therefore pairs nonnegatively, and a weight
written as the negative of a sum must have \(m_l(\alpha)=0\), so pairs
to zero. The basis expansion puts \(X\) in the nonnegative weight span.
`mem_nonnegativeWeightSpan_iff_mem_parabolic` puts its dual-number point
in the dynamic parabolic for every such \(\zeta\), hence in the defining
intersection for \(P_\alpha\). This proves the contrapositive of the
coordinate assertion used in Waldspurger (1997), §10.8, p. 222.
