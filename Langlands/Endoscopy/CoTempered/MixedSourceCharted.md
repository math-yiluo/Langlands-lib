# Geometric inputs to charted mixed comparison

`MixedSourceChartedStatement` constructs `MixedAllCharts.Charted` for a family and its swap in [AGIKMS §7.6, step (c)](https://arxiv.org/abs/2410.13504v3). This is the [charted comparison](MixedAllCharts.md) at one pair of keys. The algebraic matching datum and the matrix coefficient field are in the same universe.

Use charted keys for the same normalized matching datum, and let `hK` be the [key change theorem](MixedChartedKeys.md). Take a common model for duality at the source, with ordered component-zero cuts and a relabelling by the packet rows. Suppose the ordinary algebraic group is connected reductive and the standard ordinary Levis are reductive groups of points over the ground field of the matching datum. Require the model induction identity. For the standard labels require preservation of finite length by both normalized functors and [the subgroup conjugation condition](MixedSourceConjugation.md) for a label and its mate. For each pair of rows require twisted charts with [the geometric ray data](MixedSourceGeometry.md) for the source complex of the change selected by `hK`.

Then the given charts satisfy `MixedAllCharts.Charted` for the model duality and with the Levi test index universe equal to the maximum of the group and field universes. The construction is conditional on those ordinary and geometric inputs. It applies without assuming that the source key is co-tempered.

For every choice of marking, [local partners](MixedAllMatching.md) on this same matching datum also give `MixedAllMatching.AtKeys`. Thus the local solutions and all Levi comparisons use a single pair of charts.
