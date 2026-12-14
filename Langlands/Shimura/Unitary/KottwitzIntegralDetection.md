# Detecting integral coefficients by geometric evaluations

The relative product comparison for the integral charts in Clozel (1990), §6.1, pp. 282–285 and Kottwitz (1986), §4, pp. 249–250 requires an entrywise test for integrality after scalar extension. This module derives the test for an arbitrary finite family of finite products of field factors over the chart base.

`chartFactorEmbedding` regards a base algebra embedding as a p-adic embedding via the base field equivalence. The canonical norm formula identifies the preimage of the geometric integers with the integers of `chartFactorData`.

In `chart_integral_iff`, every evaluation factors through a single field by two applications of `exists_component_evaluation`. The resulting ring map respects base scalars because the original evaluation does. Conversely, for any specified field, consider the idempotent supported on that field alone. Joint injectivity gives an evaluation that is nonzero on the idempotent, so that evaluation has to select the specified field. Thus the norm test applies to all factors.
