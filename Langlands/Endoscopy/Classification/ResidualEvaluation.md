# Ordered evaluation before the ambient second character relation

Fix a proper induction $p$ at $x$ with residual key $y$, a `MatrixChart` $C$ for its parabolic model, transfers $D$, a residual representative $s$, and `PrincipalDescent` data $R$ at $s$. Write $s^+$ for `pad p.keep s`. Keep the nonarchimedean and second countability hypotheses of the chart and descent. The parabolic model and the GL factors are the same throughout.

`PrincipalDescent.Evaluation` requires `KernelRows` for the upper cuts and `PrincipalSum` for every supported upper test. The second requirement is independent of any `OrderedResidual.Result` at the upper key. `Evaluation.of_image` obtains this requirement from a `ReferenceChart` with `Generated` at $x,s^+$. Indeed the singleton case of `matchesSum_iff` gives `Realizes` from the upper ordered geometry, so `PrincipalSum.of_image` applies.

`Evaluation.ordered` assumes the smallness of the principal cosets in the embedding universe, the twisted parabolic induction trace statement, and `TensorRelation` for the residual packet and the ordered choice at $y,s$ for every length. For a supported upper test $f$, take any finite sum matching $f$ at $s^+$. Its sum of ordered values equals

$$
  \operatorname{distribution}_{y}(s,C.\mathrm{residualMap}(f)).
$$

To see this, choose a principal sum for $f$. The two sums have the same orbital vector by the upper geometry. Apply `KernelRows.sum_eq` with ECR1 at the two upper factor keys from `R.F`. For each term of the principal sum, `PrincipalDescent.linked` gives a link to the sent pair, so `Factors.value_eq` preserves the value. By `PrincipalDescent.descend` the whole sent sum matches the contracted test, which has the required residual support. Apply `TensorRelation.apply` at the length of the chosen principal sum, even if this length is zero or differs from the original length. In particular a lower `Generic.ProductECR` suffices by `ProductECR.tensorRelation`.

For `action_pad` add second countability of the residual group, the ordinary parabolic induction trace statement and a `ComponentAction` $M$ on these induced representations. The same residual distribution equals $M.\mathrm{value}(s^+,f)$ for every upper test. By `ProperInduction.alignment` the class of $s^+$ shifted by the upper Arthur element is the class of the padding of the shifted residual representative. On each occurrence the action therefore scales the identity by its residual pairing. Pull the scalar through the twisted distribution and use `twistedDistribution_one`. On the ordinary distribution use `ConstantTerm.trace` for `C.compatible`, then `C.trace` and `C.residual_trace` to identify it with the character on the contracted test. The group kinds agree, so the normalizing indices agree. The sum retains every occurrence separately.

`Evaluation.action` combines the equalities to give the ordered comparison of `MixedTests` at $s^+$. This uses no ambient ECR2. The factor ECR1 hypotheses still require justification even when a factor has the full degree. The result assumes the action, geometry, generation and comparison data and does not extend the comparison to arbitrary unpadded representatives.
