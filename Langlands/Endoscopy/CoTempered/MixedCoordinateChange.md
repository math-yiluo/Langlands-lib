# The pinned GL coordinates of a charted change of keys

In [AGIKMS](https://arxiv.org/abs/2410.13504v3), the proof of Lemma 7.6.2
uses Corollary 4.5.3 for the smaller mixed parameter. The quotient of signs
in Lemma 4.4.4(2) involves the signed GL comparison. This module makes an
internal choice in that comparison explicit so that one can calculate the
source Jacquet cuts in the original matrix coordinates.

Fix [charted keys](MixedChartedKeys.md) `Kc` and a [row pair](MixedKeyRows.md)
`P` for the family and its swap. The row pair supplies the GL spaces, the
actions and the terminal comparison. The charts supply a single map to the
matrix group that realizes the rows on both sides, together with compatible
matching data. `ChartedKeys.Realization Kc P` consists of a key change `Y`
for the scalar `P.β` with three specified properties.

* Its change on GL is the source chart composed with the inverse target chart.
* Transport the complex to the source degree. The inverse of its group
  identification, evaluated at a source chart point, returns `Kc.coord`
  at that point after identifying the matrix sizes by `P.degree` and
  `Y.groupIndex`.
* Its involution on matrices in this presentation is the pinned `glTwist`
  for the given field involution.

`ChartedKeys.realize` chooses compatible presentations of the two rows
from the chart hypotheses, retaining their representations, actions and
terminal comparison. On the common parameter space the two group maps
send the same matrix to the prescribed source and target points. Inverting
the target map gives the change of charts at each target point. Surjectivity
of the target chart extends the equation to the entire group. This lets
`keyChangeOfMatchingData` use the given matching comparison. To identify
the source complex, `at_source` eliminates the equality of the group indices
and then the equality of the degrees. The group map and twist then reduce to
the source row map and the pinned involution. Injectivity of the group map
gives the claimed inverse formula.

`Realization.twisted` substitutes the change of charts into the twisted
distribution formula. `Realization.involutive` pulls back through the
surjective source group map and reduces the square of the twist
to the square of `glTwist`, which is the identity. No coordinate formula for an
arbitrary realization of the same distribution is assumed.
