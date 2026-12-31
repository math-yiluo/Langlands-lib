# Descent on an orbital basis under the dimension bound

The arithmetic hypothesis comes from Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.6.1 (Hyp), p. 157. The weighted
limit and descent on Levi intervals are motivated by II.1.5, pp. 194–196,
and II.1.7 (9)–(11), pp. 202–203. The construction is a conditional step
toward the comparison of central shifts in II.4.6–8, pp. 306–309.

`Stages.induced_of_separation` works on a single interval $[L,H]$. It uses
`IntervalTests`, the twisted centralizer restriction statement, and separation
of constants on the center of $L$. Detection by the tests writes the induced
distribution as a finite linear combination of measured points with normalized
integrals. For each intermediate $R$ the restricted basis coefficients follow
from the centralizer formula at $H$ by `factors_of_upper`. The original and
induced characters are related by the torus map of `LeviArcs`. Motion of the
classes gives the required orbit pairs and slice data.

For each measured point the normalized integral supplies a moving family.
`arc_coefficient_eq` identifies its restricted coefficient. The unit integral
graph then gives both membership in the span of unit terms and equality
of the scalar with the limit of the weighted sum. The last change of summation
index simply replaces the subtype of the interval by the filtered finite sum.

`BasisIntervals.changeTranslation` transports the same basis data across
translations that agree on raw test functions. Their induced actions on the
orbital quotient and its dual agree, and the induction laws in stages depend
only on the action on tests.

`BasisIntervals.descent_of_bound` obtains separation on the original and all
smaller centers from `separates_of_bound`. It applies `descent_of_basis` to
the original normalized formulas and the induced orbit identities. The result
includes the expansion for **every** geometric distribution, with the unshifted
ordinary value as its constant. `chartDescent_of_bound` uses the transported
data when the motion is given in a different indexing. The dimension bound
on the absolute root count and `ExponentialBound` suffice here for separation.
The basis interval hypotheses and `TwistedRootRestrictionStatement` remain
explicit.
