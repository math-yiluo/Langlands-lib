# From Jacquet powers to the scalar local intertwining relation

`StarPowerApplicationStatement` is a conditional reduction of the scalar
part of Theorem 1.10.5(2) in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), using Corollary
6.5.2 and §§7.2–7.6. It also gives `StarDistinguishedAt` at every key
in range. Both conclusions refer to the original local system.

Assume the ordered application and its lemmas, the normalization, orbital
and matching statements, the odd restriction and table separation, the
power steps and the listed joint, row, table, power and initial results.
For the chosen group assume packet and tempered input, table pairings,
the trivial endpoint and standard range. Fix a common field, an Aubert
family with row models, its star and virtual properties, the in-range
spectral comparison, and names in bijection with the field labels.

The remaining data are on the degree restriction. `OrderedSwap.ChartData`
uses duality, ordered rows, fibers, terminal determinant comparisons and
matched inductions. It requires `OrderedNormalization.Data` on each
presentation and also on the swapped single-block presentation in a
matched pair. Assume the analytic chart comparison. Given the resulting
ordered inputs require the following two constructions.

* `StarSegmentModels` supplies a tower of Jacquet functors, finite series,
  nonzero segments of the specified ranks, sign, measure and action data,
  same-family shortened parameters and transfer diagrams with scalar
  recursion. At an odd vanishing power it asks for the one-pair laws of
  `InitialBounded.Segment` on the family of the source. On rows with the
  actual operators it also requires the initial or first models as
  appropriate, Jacquet recursion and the exceptional mixed case.
* Supply `StarOneDiagram` at each realized single marked presentation,
  with its given counts.

This formulation keeps the geometric, spectral and analytic comparisons
explicit. The distributional implication is separate.
