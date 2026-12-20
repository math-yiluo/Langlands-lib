# The local deformation of the unramified unit

The module `Langlands.Endoscopy.Weighted.LocalDeformationProof` proves
`LocalDeformationStatement` (module
`Langlands.Endoscopy.Weighted.LocalDeformation`) as the theorem
`localDeformation`. The statement has four parts: compact reduction, split
radius comparison, paired constant separation and local realization for the
unramified unit. The sources and conventions are on the page of the
statement. They are Arthur, *The local behaviour of weighted orbital
integrals*, §§5–6, and Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1 and II.4.

## Proof

The proof is one line, and it combines two modules.

- `localDeformation_of` (module
  `Langlands.Endoscopy.Weighted.LocalDeformationReduction`) proves
  `LocalDeformationStatement` under the hypothesis
  `ChartRealizationStatement`. That module proves the first three parts
  without any hypothesis. It derives the local realization from the chart
  realization criterion, the bound $d^t\le$ `coordinateRadius` near one,
  and `ordinaryShift_of`.
- `logCharts` (module `Langlands.Endoscopy.Weighted.LogChartsProof`) proves
  `LogChartsStatement`. Its third conjunct is `ChartRealizationStatement`.

So `localDeformation` is `localDeformation_of` applied to the third
conjunct of `logCharts`, with the universe parameters $u,v,r$ shared and $s$
free.
