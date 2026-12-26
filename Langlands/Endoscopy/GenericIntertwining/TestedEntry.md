# Testing a single meromorphic entry against the Jacquet line

This reduction combines the continuation and representative changes
in the nonarchimedean setting of AGIKMS v3, Theorem 1.8.1(1),
Lemma 2.1.8 and §§2.1–2.3.

## Analytic tests

`LeviParabolic.AnalyticTestAt` means that a family of linear forms is
analytic on every flat family at the specified complex parameter.
`MeromorphicEntry.test` applies these forms to the output of a single
meromorphic entry on a flat input. A common entire denominator is nonzero
on a punctured neighborhood by the identity theorem. The tested numerator
is a finite sum of analytic products there and extends analytically at
the center. Dividing proves meromorphicity, independently of any value
assigned to the operator at a zero of the denominator.

With a compact representative, left translation sends flat output
sections to flat sections. Thus the continued target Jacquet integral
defines such a test at every point of its continuation domain.
`Lift.JacquetLine.test_entry` applies this to the ordered entry of the
original same-Levi family with scalar one. In `whittaker_of_meromorphic`
the unnormalized operator is exactly this translated entry, so
`Lift.entry_iff` supplies the germ identification. Specialization uses a
coefficient identity at parameters accumulating at a point of the domain,
which can differ from zero.

## The exceptional equation

`Component.ProjectedLine.exceptional_of_integrals` works in a possibly
disconnected ambient group. The compact self-lift \(u\) and compact source
change \(\varepsilon\) give the residual representative
\(u\varepsilon^{-1}\) in the open subgroup. The only operator entry
required to be meromorphic is the original one for \(D,u^{-1}Du\).
On the accumulating set, that entry must realize the same-Levi integral
and each projected constituent must have a convergent Weyl operator with
the common coefficient. Three measure comparisons match conjugation of
the same-Levi quotient, identification of residual and original Weyl
quotients, and restriction to the subgroup.

`Lift.realizes_normalizedOperator_one` and `Conjugator.realizes_untranslate`
give the ambient residual Weyl integral. `ProjectedLine.frequent` supplies
its coefficient equation using the projection data, flat extensions at
all parameters on the two ambient residual models, and closedness of
the residual source Levi. Returning to the original Jacquet line uses
Iwasawa decomposition on \(D\) and cancels inverse translation exactly.
`whittaker_of_meromorphic` now gives the equation on this line, hence
the exceptional equation with the translated source and aligned target.

The coefficient \(c\) must be meromorphic on the Jacquet domain. The
proof assumes the limit \(ca\to1\), the analytic correction \(\kappa\),
and \(a\kappa/r=1\) on the punctured germ at zero for the ordered pair.
It uses a normalized value of the original family at zero on a set
containing both parabolics. Construction of this value, the constituent
coefficient computation, and verification of these data for concrete
groups are separate inputs.
