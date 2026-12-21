# Factoring the packet charts

In the reduction to a maximal parabolic in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, §6.2,
pp. 104–105, two parabolics enter the proof of Lemma 6.2.1. One merges
the general linear factors. The other separates the final factor from
the preceding ones. `ChartFactorizationStatement` applies these two
constructions on the presentations in a family of packet charts.

`PacketCoordinates.ChartAnalysis` specifies the following analytic
data for the models in `FromChart`, including the topological hypotheses
of the descent statements.

* For each chart with at least two general linear factors there is a
  `PermutationRealization` through a merged induction with closed block
  parabolic. Each of its operators satisfies `UntwistedGL.RowModel`
  for the permutation read in the order of this merged Levi. This compares
  the normalized operator and the inducing extension separately on the
  corresponding section spaces.
* For each direct, inner and outer triple from the charts with matching
  residual keys and ordered labels there is a `StageRealization`. It
  describes the analytic lines for the inner reflections and for the
  final reflection on the intermediate summands.

Assume the equal-exponent and co-tempered row identities for general
linear groups. Assume also that the table presents every parameter, its
blocks have a common realization up to change of basis and the character,
duality and good-type conditions in `CatalogConditions` hold. Then these
analytic data give `Factors` for the charts. Moreover, every residual
parameter in these presentations is co-tempered. This last assertion
relates the block condition in the source row to the actual parameter
of its key. Existence of the analytic realizations is a hypothesis.
