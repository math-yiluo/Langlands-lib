# Choosing the two parabolics in packet coordinates

`ChartCutsStatement` implements the choice of parabolics in the transitivity
argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets*, §6.2, pp. 104–105. It uses the packet
charts of `PacketCharts` and the multiset condition of `LeviCut`.

For a fixed system of charts, `FromChart Y x p P` records that the stage
$P$ is a model of the chart at the actual presentation $p$ of $x$ in range.
It retains the underlying presentation even after identifying packet levels
and transporting the number of GL factors. The result assumes four inputs.

* `MiddleKeys` gives a key of the same family with compatible good types
  and with the residual multiset enlarged by two copies of each GL block
  except the last. This is a condition on the parameter table.
* The residual key of each presentation in range is co-tempered.
* `ChartPermutations` supplies normalized GL permutation actions for each
  such model with at least two GL factors.
* `ChartDescent` supplies `StageMaps` for models of a direct presentation
  and two successive presentations, given the residual key identifications
  and the matching ordered blocks of the models.

The conclusion `Factors Y` chooses the two charts and a common intermediate
level before choosing any summand embeddings. Every model of the direct
chart then has a normalized permutation action and a comparison with every
pair of models of the two chosen charts. The result does not construct the
analytic operators or the intermediate key.
