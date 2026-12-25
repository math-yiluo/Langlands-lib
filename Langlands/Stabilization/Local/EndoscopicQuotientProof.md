# Evaluating the sum on the transfer range

`Weighted.endoscopicQuotient` proves `EndoscopicQuotientStatement` for the
passage from single data to presentations of geometric distributions in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.9, p. 969, and the reduction to one transferred distribution used in
VIII.4.1, p. 970. The first conjunct takes `WeightedQuotientLaws` (the kernel
argument of II.1.15) as its hypothesis, as the statement does.

`family_apply` evaluates `weightedFamilySum E U I` on a family as the finite
sum of the individual forms.

`presentation` forms the common map on each relevant induction space as the
sum $J_r = \sum_l d_{r,l}\, Q_{r,l}$ of the weighted lower maps. The descent
hypothesis says that each placement of the datum gives $J_r$. Reindexing the
sum by the permutation attached to an automorphism leaves its value unchanged,
so $J_r$ is invariant under the automorphisms. The hypothesis
`WeightedQuotientLaws` now applies with these common maps. Its identity
$G(T d) = S d$ on presentations, evaluated at a fixed test function and with
the finite sum expanded by `family_apply`, is `Computes`. Two presentations
with the same transfer sum then give the same sum of individual values,
since both equal the value of the same linear representative.

`singleTransfer` uses a family supported on a single index (`family_single`).
In the sum of transfers and in the sum of the individual forms every other term
is zero. Applying the identity to this family gives the condition for each
datum separately. Conversely, write a point of the transfer range as the sum
of transfers of a family, sum the individual identities and move the proposed
linear form through the finite sum.

For `supportTransfer`, fix the test function. Choose compact sets for all
individual forms, then compact sets on the ordinary side controlling their
correspondents modulo the actions. Their finite union is compact. Suppose
the ordinary support of a distribution misses its saturation, and take a
presentation satisfying the matching hypothesis. If a stable support met the
corresponding stable saturation, a matching point of the ordinary support
would belong to the ordinary saturation, a contradiction. Every individual
form therefore vanishes and `Computes` gives zero.
