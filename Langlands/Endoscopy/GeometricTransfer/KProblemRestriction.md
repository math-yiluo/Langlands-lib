# Restricting a K-space transfer to a relevant Levi

The extended image in Mœglin–Waldspurger, volume 1, I.4.11, pp. 95–96, compares stable restrictions of transfers with transfers of the source constant terms. Here the comparison is proved on the real K-space quotients in fixed measures, subject to explicit geometric and analytic hypotheses.

`KOrbital.Terms.Comparison` assumes that the Levi components map injectively into the ambient components. On each component in the image it requires the restriction and algebraic norm comparison of `Component.Term.Comparison` with the same auxiliary parabolic. On the remaining components it requires empty rational norm loci at every common ambient lift of a lower matching row.

`Comparison.rows` uses the parabolic orbit identity. The lower sum is reindexed by the embedding of the component sets, with each term identified by the component comparison. The sum over this image equals the whole ambient sum because each omitted contribution vanishes.

A distinguished Levi component supplies the stable class comparison on the common rows. From the two parabolic statements its chart also gives a stable test integral by `Component.Term.Comparison.stableTerm`. `Comparison.commute` works for any `RealStable.LeviTerm` on this chart. It assumes density of lower norm rows with a simultaneous ambient lift, closed zero sets of the lower stable orbital forms, a continuous source restriction realizing the component integrals, and transfers satisfying the matching rows at both levels. Evaluating both composites at each lifted row gives the equality of sums above. Separation by these dense evaluations yields equality on the whole source quotient.
