# One parabolic calculation for a selected packet

The local induction follows Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3,
§§1.6 and 1.10. The two criteria concern different ranges of parameters.

* `WholeTests` combines the operator calculation on the [identity
  parabolic](WholeIsolation.md) with an assigned isolation and its comparisons
  in row coordinates. When `TowerStrings` holds for this tower, the underlying
  tensor catalogue supplies the duality on paired summands needed for
  `IsolationAt`. In fact `dualDimensions_of_strings` deduces `DualDimensions`
  from strings for every coefficient field. For each field choose a classical
  index over it and take degrees in the comparison with the conjugate dual.
* `SpanningAt` requires [general linear strings](PadicLate.md) and
  [one parabolic calculation](SpanningInduction.md) in row coordinates
  only for a co-tempered parameter which is non-tempered and fails the
  distinct-good condition. `SpanningAt.of_charts` derives this input from
  `InductionCatalog` and `OnePairCharts` in that range. The catalogue gives
  both the strings and pair removal, so the chosen block can be taken to
  be a single block.

`FirstPacket.unitary_of_spanning` uses `FirstPacket.unitary`. That lemma
uses tempered unitarity or the earlier discrete fibre where applicable.
In the remaining case `unitary_of_spanning` uses strictly smaller conclusions,
the current relations, the ordinary induction trace formula and the supplied
parabolic data.

`PadicCoPrinciples.spanningThroughFive` assumes the pure rows through a
bound $N\le 5$, the earlier and spectral comparisons strictly below $N$
in `PadicPrior`, and dimension compatibility when $N\ge4$. When $N=5$
it retains the [degree-four input](FiveRows.md) of `belowFive`, including
its `OriginAt` clause. These hypotheses give the smaller conclusions and
hence the pure range for the chosen index. At the chosen parameter, only
the mixed case requires `IsolationAt` to obtain `FirstPacket`. The separate
implication to unitarity takes the earlier fibre at this key, the ordinary
trace formula and `SpanningAt`. The theorem supplies neither the global
comparisons nor the test matching used for parabolic descent.
