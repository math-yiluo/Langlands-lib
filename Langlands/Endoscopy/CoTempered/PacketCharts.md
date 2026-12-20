# Cutting a parabolic before choosing its packet splittings

`PacketChartsStatement` is a reduction used in applying the transitivity
argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.2. It separates a cut of the inducing data from
the subsequent choices of irreducible summands.

`InRange G` selects co-tempered parameters on the indicated group or in
strictly smaller degree. For each parabolic of each such parameter,
`Chart` specifies the two packet rows, block data and the lift to use
for each normalized action. `Chart.models` ranges over the resulting
presentations for all actions, realized counts and actual splittings.
`AtParabolic` indexes one such class by its two levels and block count.
These indices allow two consecutive inductions to use exactly the same
intermediate packet and representation models.

`Factors` asks for an inner parabolic and a one-block outer parabolic at
every cut with at least two blocks, with the intermediate level in common.
The choice precedes the choice of embeddings. Each model of the original
parabolic must have a normalized merged GL permutation action, and each
triple of models of these parabolics must admit the section maps and
operator comparisons of `StageMaps`. These include the identities of the
retained blocks and of the last block.

Assume these comparisons, compatibility and multiplicity-freeness of the
packets in range, the normalization and residual extension identities,
and the prescribed tests on every realized one-block splitting. The
conclusion gives a tower satisfying these tests, with normalized GL
actions, for **each given** realized splitting in range. The statement
requires the comparisons on whole inductions. It leaves the construction
of the induction charts and the analytic verification of those comparisons
as separate inputs.
