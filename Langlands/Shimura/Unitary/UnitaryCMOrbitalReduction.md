# Orbital reduction for the CM chart

This module isolates the remaining Satake hypothesis in the unitary
comparison of Clozel (1990), §6.1, pp. 282–285.

A `ChartLift` gives a Schwartz–Bruhat function on the chart subgroup
which pulls back to the complex evaluation of a rational Hecke element,
together with an ambient spherical extension. Openness of the level makes
the quotient discrete. Finite support in that quotient puts the support
of the test in finitely many translates of the compact subgroup level.
Both invariances follow from those of the given Hecke element. For each
CM chart, lifting the local level multipliers to central elements shows
that ambient double cosets restrict to chart double cosets. This supplies
the extensions on both sides.

`unitaryRegularStableMatching_of_tensorIdentity` assumes regular matching
for local norm pairs and the product Satake identity for the two ambient
extensions. The regular unit theorem already gives finite representatives
for the two fibres independently of the test functions. For arbitrary
representatives and the measures in the matching statement, `cmTransport`
provides the reference Haar measure. The chart maps take the given levels
to the intersections with the product levels, so the transported measures
have the required normalization. `kernel_matching` gives integrability
and equality of stable sums. If the norm fibre is empty, the twisted sum
has no terms, which gives the required vanishing on the ordinary side.
