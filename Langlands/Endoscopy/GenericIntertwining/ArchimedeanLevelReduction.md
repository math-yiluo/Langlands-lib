# Normalized comparisons induced from a Levi subgroup

This module derives a step of the archimedean comparison of AGIKMS v3, Theorem 1.8.1, using the induction in stages of §§2.1–2.3 and the pinned normalization of §1.7. The split specializations use the local factors of Appendix A.6 through `ArchimedeanIntegralComparison`.

## The induced comparison

Let $Q,S$ be parabolic pairs in the zero Levi of $P$. Take an irreducible unitary Hilbert coefficient $\sigma$ for $Q$ and imaginary parameters $x,y$ for $Q,P$ respectively. `WeylLift.comparison_of_refinement` transfers an inner `ComparisonAt` for $w:Q\to S$ to the ambient lift at the combined parameter $z$. In particular, if the inner ratio is $r$ and $N$ is the normalized ambient family, it gives regularity at $z$ and the functional equation with operator $r N(z)$, source functional $\Omega(z)$ and target functional $\Omega'(w_{\mathrm{amb}}z)$.

The inner and ambient families must be `ByIntegral` for the inner measure and its pushforward, with the ambient multiplier obtained from the inner multiplier by projection to the $Q$ coordinate. The inner measure is Borel, finite on compact sets and satisfies `MeasureLaw`. `JacquetStages` is required on both sides with a common outer cell of s-finite measure. It supplies entire ambient Jacquet families and their hereditary formulas in a translated cone.

The proof transfers irreducibility and unitarity along the zero Levi equivalence and the ambient Weyl lift. The unitary admissibility theorem then applies to the target. `measurePreserving_quotientEquiv`, existence of opposite representatives and `refinementMultiplier_apply` discharge the geometric and scalar hypotheses of `comparison_of_level_integrals`. The multiplier equality holds on the entire product parameter space.

## Split Levi steps

For a split chart, `finite_quotientMeasure` identifies the quotient parametrization with the composite of the radical coordinate homeomorphism and `projection`. Pushing forward the additive Haar measure thus gives finiteness on compact sets. `SplitRadical.law` supplies the measure law.

`real_level_comparison` and `complex_level_comparison` use a minimal inner pair $Q=S$, a Weyl representative given by the chart, a nonzero bounded functional satisfying `SplitCompact` for a character of exponent zero, and the respective compatible scales $c^2=|a|$ and $c=\lVert a\rVert$. For the associated single grade $B$ and $k=1$ over the reals or $k=2$ over the complexes, `pinnedMultiplier` evaluates the reciprocal of `B.inverseArthur` at $t(H/k)$. The ratio transferred to the ambient equation is `B.ratioAt` at $x(H/k)$. This is the ratio of the dual $L$-value at $1-x(H/k)$ to the original $L$-value at $1+x(H/k)$.

Both results apply the corresponding inner comparison to supplied entire inner Jacquet families and use their evaluations in the two `JacquetStages` hypotheses. They assume `CuspidalJacquetExistence` and the two `ByIntegral` realizations. They do not construct those analytic inputs or identify all maximal steps with split charts.
