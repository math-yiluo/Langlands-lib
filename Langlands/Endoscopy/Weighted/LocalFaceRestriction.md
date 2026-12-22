# Restricting the face weight to its Levi

In the Levi splitting of Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, arXiv:2611.26750v1, §16.1 and Lemma 16.14,
the Levi index of an integral forgets the choice of parabolic. The
following argument checks this independence for the restriction of the
projected weight to the Levi in the integral local model.

`LocalLevi.faceGroup` is the subgroup of rational points of the
dynamic centralizer of a torus cocharacter. It is determined by the
zero roots and is the image of the rational points of the model's
cell Levi.

Suppose a chart refines the face of a direction $ν$ and $g$ belongs to
its Levi. Write $g=mnk$ in that chart. Decompose $n=zt$ in the larger
parabolic, with $z$ in the face Levi and $t$ in the larger parabolic's
unipotent radical. The latter lies in the original chart's radical, so
$z$ still belongs to the chart's radical. Since $g^{-1}mzt=k^{-1}$ is
integral, integrality of the Levi factor gives $g^{-1}mz$ integral.
This yields `chart_factor_faceGroup`.

For a second direction with the same Levi, take a commuting refinement
of it by the original chart's cocharacter. Its centralizer is the
original chart Levi. Its unipotent radical contains the intersection
of the chart radical with the face Levi. Consequently $z$ contributes
zero to the new height too. The two heights at $g$ are both the
valuation height of $m$. This gives `exists_refining_height_eq`.
Applying it in both directions identifies the ranges of the projected
vertices and hence the volumes of their convex hulls in
`LocalLieFamily.faceWeight_eq_of_mem`. The assertion concerns arguments
in the common Levi, with no assertion of pointwise equality on the
whole ambient group.
