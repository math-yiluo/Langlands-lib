# Rational parabolic positions for generation

For the induced representations in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §1.10, pp. 29–31](https://arxiv.org/abs/2410.13504v3), the [finite generation criterion](ProperGeneration.md) requires contraction in one positive presentation. This file derives that hypothesis from rational parabolic data.

`ParabolicModel.RationalPosition` asks for a rational chart of a connected reductive group over a nonarchimedean local field, an opposite parabolic pair in that chart, and an open group embedding into the ambient group. The image of the common Levi must lie in the inducing subgroup. The image of either one of the radicals must lie in the kernel of the projection. This permits a chart on an open subgroup of a disconnected group. No equality of the two Levi groups is needed.

`RationalPosition.opposite` applies `rationalOppositeIwahoriBasisStatement` on rational points. The three inverse image identities for the Levi and radicals follow from the chart. Mapping the basis by the chart equivalence gives a two-sided contraction basis for the concrete pair.

`contracting` takes the images of the three subgroups under the open embedding. The chosen Levi normalizes the chosen radical by the semidirect decomposition, and the inclusion of normalizers survives taking images. The two-sided basis maps by `HasOppositeIwahoriContractionBasis.map_of_radicals` since both radical images lie in the range. For the opposite choice of kernel subgroup, one exchanges the two contractions by inverting the contracting element. Thus the image subgroups satisfy `ParabolicModel.Contracting`.

`of_matches` applies this criterion to the membership tests of `OrderedGeometryPair.Matches` in either orientation. Conjugating the chart equivalence by its translation gives the required open embedding. The Levi membership test gives elements in the image of the lift, and the radical membership test gives elements in the kernel. The existence of the chart and these membership tests remains a hypothesis.
