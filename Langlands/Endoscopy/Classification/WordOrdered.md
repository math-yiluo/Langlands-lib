# Word comparisons from ordered Levi lifts

This module combines the [ordered Levi calculation](../CoTempered/MixedLeviOrdered.md) with the [degree induction for determinant partners](WordPartners.md). The mathematical setting is the determinant convention, intertwining relations and induction of [AGIKMS, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Remark 1.6.2 on pp. 22–23, §1.10 on pp. 29–31 and §7.6(c) on pp. 132–136. The reduction is internal. It assumes `MixedLeviOrderedStatement` and its comparison lemmas.

## Data for a positive-length presentation

`OrderedChart` requires an ordered lift over a common field of standard modules. For a full even orthogonal target it also requires a reflection comparison on classes conditional on the dimension identity under conjugate duality, residual ECR2, residual constancy on fibers and the signed Levi calculation. The field and lift may depend on the presentation.

`OrderedBelow` requires second countability and a choice between whole-presentation generator tests and one such positive-length chart at each smaller even orthogonal key of positive degree. `OrderedTests` uses charts and normalized models at **every** positive-length presentation of the target. It retains word comparisons, the principal comparison, empty geometry, unit and residual extension calculations at length zero, and second countability and whole-presentation generator tests in the even orthogonal case.

## Order of the deductions

* `ordered_signed` applies the ordered Levi calculation given a determinant action at the residual key. The degree inequality is strict there because the presentation has positive length.
* `ordered_reflect` proves the comparison for each proposed residual twist and action. That very action supplies the hypothesis of `ordered_signed`. Residual ECR2 comes from the packet input below the degree bound and constancy comes from the smaller packets.
* `ordered_actions` now applies `evenAction_below` with these comparisons, obtaining determinant actions below the bound. This induction uses only smaller intertwining relations.
* `ordered_reflectionTests` uses the resulting actions at all proper residual keys to compute the signed Levi data and, in the even orthogonal case, the occurrence pairs. The dimension identity gives vanishing of the determinant on the central representative. The empty presentation uses the separate length-zero hypotheses.

Finally `WordPacket.lowerOperators` extracts the three smaller-key hypotheses uniformly in the field. For a non-tempered parameter, `wordAt_of_ordered` takes these from smaller word packets and reads the dimension identity from the tower strings. The proof uses only `P.packet` and `P.endpoint` from its hypothesis `P : L.PureRange C G`. Given reflections and the tests above, it applies [the word argument](WordReflection.md) to obtain `WordAt`.

In the mixed application the target is neither tempered nor co-tempered, so the target scalar relation and multiplicity one are not assumed. The theorem also allows a non-tempered parameter with a co-tempered witness `hc`. In that case `(P.co ψ hc).2` already supplies both assertions at the target.
