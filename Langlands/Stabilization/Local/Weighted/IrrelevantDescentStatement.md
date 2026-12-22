# Vanishing on distributions induced from irrelevant Levi subgroups

`IrrelevantDescentLaws` isolates the summation and induction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.14(iii), especially pp. 238–241, (7)–(10), and the reduction to (22).

Fix the transfer family `E`, the source index `m` and the stable weighted
maps `S` of `endoscopicWeighted`. Work in the distribution space of the
source datum. The intended `I k` is spanned by inductions from irrelevant
Levi subgroups of dimension $k$. The first hypothesis expresses reduction
by support. Modulo inductions from smaller dimensions, the generators can
be taken from `B k`. In MW these are the cases of no corresponding Levi
and of support outside the norm image. The reduction uses stable induction
from a proper Levi and transitivity of induction.

For each remaining generator the second hypothesis supplies stable descent,
regrouped by the dual Levi $l$. At parameter $t$, the summand including the
endoscopic factor must be $\sum_l c(l,t)X(l,t)$, where $X$ represents the
stable terms pulled back to the ambient test space and $c$ the product of
coefficients. For each $l$ the finite parameter set is partitioned by an
equivalence from a disjoint union of groups. The coefficient is constant
on each coset. Either this coefficient vanishes, all the pulled back terms
vanish, or the unweighted terms on that coset have the transition and
support data of `IrrelevantCoset`. Zero contributions can be included as
singleton groups.

The conclusion is that the sum of all `I k` lies in the kernel of
`endoscopicWeighted E m S`. This formulation takes as inputs the geometric
support reduction, the identification of the descent terms, the coset
partition and coefficient comparison, and the auxiliary transition and
character data. In particular it does not establish the comparison of
transfer factors in (11)–(21).
