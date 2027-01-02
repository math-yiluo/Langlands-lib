# Transporting the mixed cutoff estimate to the maximal parabolic quotient

`maximalCutoffIntegrability` proves `MaximalCutoffIntegrabilityStatement`
with the threshold of `mixedLeviCutoff`. This choice precedes the choice
of either eigenrow, the maximal parabolic and the truncation parameter.

Take the outer index to be the set of all simple roots, so the outer
parabolic is the full group. The lemma `eigenrow_top_form` makes each
representative a square-integrable inducing form for this parabolic.
Indeed, `RepresentsEigenrow` gives automorphy and invariance under the
canonical rational subgroup, which contains the canonical split centre.
Evaluation on quotient representatives agrees almost everywhere with
the given $L^2$ class. These facts supply the hypotheses of
`isSquareIntegrableInducedForm_of_isIso`. The levels and eigenvalues
of the two rows may differ.

Use $g$ as the first form and $f$ as the second. For the inner index $S$
the kernel simplifies in two steps.

1. Expand the relative truncation at $S$. Each strictly lower term is zero
   by hypothesis. At $S$ the relative quotient has one coset, the sign and
   the chamber factor are both $1$, and invariance of $C_Sg$ under $P_S(F)$
   removes the chosen representative. Thus $\Lambda^{T,S}g=C_Sg$.
2. As $S$ omits one simple root, the alternating cone sum
   `ArthurRelative.sum_tauHat_mul_tau` has only the two endpoints. Their
   signs are opposite, the diagonal chamber factors are $1$, and the sum
   is zero. This identifies $\tau_S^G$ with $\widehat\tau_S^G$.

At zero twist and identity translate the resulting kernel is the pullback
of $u=(C_Sg)\widehat\tau_S^G(H_0-T)\overline f$ under the norm-one group
isomorphism $e$ from the full Levi. The function $u$ is measurable and
invariant under the rational parabolic by the transformation rules for
the constant term and the chamber cutoff and the rational invariance of
$f$.

For the measure comparison, `mem_normOne_parabolic` tests membership
in the rational parabolic subgroup of the norm-one group by membership
in the ambient rational image. Thus
`map_intrinsicParabolic_mem_rationalImage_standard` shows that $e$ takes
the intrinsic rational subgroup into $P_S(F)$.

The general transport lemma `integrable_out_of_fundamental_bound` uses
only this inclusion to compare the subgroups. The inverse image by $e$ of the chosen
$P_S(F)$ fundamental domain is disjoint from its nonidentity translates
by the intrinsic rational subgroup. By
`LeftCosetSpace.setLIntegral_le_setLIntegral_fundamentalDomain`, the
integral of $|u\circ e|$ over this inverse image is bounded by its
integral over the intrinsic fundamental domain. The latter is finite by
the mixed estimate. The ambient Haar measure is a finite scalar multiple
of the transported Haar measure, so the integral of $|u|$ on the target
fundamental domain is finite. Invariance gives measurability on the
quotient and identifies its norm integral with this last integral.
