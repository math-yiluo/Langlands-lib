# Unitarity from a span of matching pairs

This criterion combines [descent at the Arthur element](OriginSpan.md) with
the induction order in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local
intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.6 and 1.10. It concerns a single target key and the packet assigned to it.

`SpanningInduction` allows either of two choices.

* A presentation with at least one general linear block can have a
  normalized model among the given intertwining operators. Here the
  operators and the packet are related by ALIR in the application.
* An arbitrary proper induction can have a `SpanningModel`. This requires
  a nonarchimedean second countable ambient group, a normalized parabolic
  model and an `OriginChart` whose test pairs span the graph of residual
  descent on tests supported on the identity component.

In the second case `ParabolicModel.levi_second` embeds the Levi by its
continuous section followed by subgroup inclusion. Each factor embeds in
the product by setting the other entries to the identity. Hence all the
second countability conditions for [ordinary traces](OriginChart.md) follow
from the one on the ambient group. `SpanningModel.of_chart` uses
unimodularity of the groups and the given coordinates to prove normalization.

For a presented non-tempered key failing the distinct-good condition,
`spanning_of_removal` uses `PairRemoval` to select just one block. The
self-dual case uses the first option and the other case uses the second.
For p-adic data `OnePairCharts.spanning` supplies these inputs by restricting
the charts and using the matched test pairs as generators.

`LocalSystem.unitary_of_spanning` assumes the lower degree conclusions,
`TowerStrings`, the relations at the target, the ordinary induction trace
formula and `SpanningInduction`. The tower and lower degree inputs give
invariant positive forms on the normalized inductions. In the first case
ALIR identifies the target occurrences with summands. In the second case
ECR2 at the target and the strictly smaller residual key gives the character
comparison on the span. The ordinary trace formula then identifies the sum
of induced characters with the target sum on identity-component tests.
`Comparison.induction` yields unitarity there without an assumed splitting
or finite length of the induced representations. Both cases prove unitarity
of all target members.
